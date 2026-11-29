import OMAStatements.S_oeis_a165064
import Mathlib

/-!
# Proof of OEIS A165064

Proves Colin Barker's rational generating function for the number `a(n)` of cycles of `n`-digit
numbers (including fixed points) under the base-6 Kaprekar map `A165051`.

## Overview
1. For `n >= 2`, the Kaprekar image of an `n`-digit base-6 number depends only on the non-increasing
   multiset of `n / 2` digit differences `(t5, t4, t3, t2, t1)` with `k = sum t` and `2 * k <= n`.
   Borrow propagation yields an exact `O(1)` formula for the base-6 digits of `kaprekar m`, showing
   `kapVal n` intertwines `nextT n` with `kaprekar` and is injective on valid tuples.
2. In terms of `(hi, lo)` and `(A, B, C, D) = (t5, t1 + t4, t2 + t3, n - 2 * k)`, the digit counts
   of `kapVal n t` are affine with `O(1)` perturbations, and `nextT n` is given by an exact
   interval-overlap formula `pairCounts`.
3. For all `n >= 9`, a universal potential `phiHD` is non-increasing along every transition.
   Cycles with `t5 >= 1` everywhere are forced directly into Family 1 (`F1`). For cycles with
   `t5 <= 1` everywhere, every `phiHD`-constant transition outside the core basin `inCore` strictly
   decreases a finite topological rank `rankTag`, proved by strong induction on `B + C + D` via
   eight exact pair-deletion rays reducing to the finite box `B, C, D < 16` (`decide`).
4. This classifies all cycles for `n >= 9` into four explicit weighted-partition families
   `F1, F2, F3, F4`, while `n = 0..8` are verified directly. Combining the four rational generating
   functions with the finite correction polynomial `-1 + X + X^4 + X^5 + X^6 + X^7 + X^8` proves
   the `PowerSeries ℤ` identity by `ring`.
-/

namespace OMA.P_oeis_a165064

open OMA.S_oeis_a165064 PowerSeries

/-! ### Section 1: Difference 5-tuples and exact base-6 Kaprekar digits -/

private abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ

private def tupSum (t : Tup) : ℕ :=
  t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2

private def validTup (n : ℕ) (t : Tup) : Prop :=
  1 ≤ tupSum t ∧ 2 * tupSum t ≤ n ∧ (tupSum t = 1 → t.2.2.2.2 = 0)

private def validTupB (n : ℕ) (t : Tup) : Bool :=
  let k := tupSum t
  decide (1 ≤ k ∧ 2 * k ≤ n ∧ (k = 1 → t.2.2.2.2 = 0))

private lemma validTupB_eq_true (n : ℕ) (t : Tup) :
    validTupB n t = true ↔ validTup n t := by
  simp only [validTupB, validTup, decide_eq_true_eq]

private def hiOf (t : Tup) : ℕ :=
  if t.1 > 0 then 5
  else if t.2.1 > 0 then 4
  else if t.2.2.1 > 0 then 3
  else if t.2.2.2.1 > 0 then 2
  else 1

private def loOf (t : Tup) : ℕ :=
  if t.2.2.2.2 > 0 then 1
  else if t.2.2.2.1 > 0 then 2
  else if t.2.2.1 > 0 then 3
  else if t.2.1 > 0 then 4
  else 5

private def deltasList (t : Tup) : List ℕ :=
  List.replicate t.1 5 ++ List.replicate t.2.1 4 ++ List.replicate t.2.2.1 3 ++
    List.replicate t.2.2.2.1 2 ++ List.replicate t.2.2.2.2 1

private lemma deltasList_length (t : Tup) : (deltasList t).length = tupSum t := by
  simp [deltasList, tupSum, Nat.add_assoc]

private lemma mem_deltasList_bounds {t : Tup} {d : ℕ} (hd : d ∈ deltasList t) :
    1 ≤ d ∧ d ≤ 5 := by
  simp only [deltasList, List.mem_append, List.mem_replicate] at hd
  rcases hd with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega

private lemma deltasList_count (t : Tup) (d : ℕ) :
    (deltasList t).count d =
      if d = 5 then t.1 else if d = 4 then t.2.1 else if d = 3 then t.2.2.1
      else if d = 2 then t.2.2.2.1 else if d = 1 then t.2.2.2.2 else 0 := by
  simp only [deltasList, List.count_append, List.count_replicate, beq_iff_eq]
  rcases d with _ | _ | _ | _ | _ | _ | d <;> simp

private lemma deltasList_head? {t : Tup} (hk : 1 ≤ tupSum t) :
    (deltasList t).head? = some (hiOf t) := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  simp only [tupSum] at hk
  unfold deltasList hiOf
  rcases t5 with _ | t5
  · rcases t4 with _ | t4
    · rcases t3 with _ | t3
      · rcases t2 with _ | t2
        · rcases t1 with _ | t1
          · omega
          · simp [List.replicate_succ]
        · simp [List.replicate_succ]
      · simp [List.replicate_succ]
    · simp [List.replicate_succ]
  · simp [List.replicate_succ]

private lemma deltasList_getLast? {t : Tup} (hk : 1 ≤ tupSum t) :
    (deltasList t).getLast? = some (loOf t) := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  simp only [tupSum] at hk
  unfold deltasList loOf
  rcases t1 with _ | t1
  · rcases t2 with _ | t2
    · rcases t3 with _ | t3
      · rcases t4 with _ | t4
        · rcases t5 with _ | t5
          · omega
          · simp [List.replicate_succ']
        · simp [List.replicate_succ']
      · simp [List.replicate_succ']
    · simp [List.replicate_succ']
  · simp [List.replicate_succ']

private def kapDigitsOfDs (n : ℕ) (ds : List ℕ) : List ℕ :=
  match ds with
  | [] => []
  | d0 :: rest =>
    let k := rest.length + 1
    ((6 - d0) :: rest.map (5 - ·)) ++
      List.replicate (n - 2 * k) 5 ++
      (((d0 :: rest).getLast (by simp) - 1) :: (d0 :: rest).dropLast.reverse)

private def kapDigits (n : ℕ) (t : Tup) : List ℕ :=
  kapDigitsOfDs n (deltasList t)

private def kapVal (n : ℕ) (t : Tup) : ℕ :=
  Nat.ofDigits 6 (kapDigits n t)

private lemma ofDigits_append (l1 l2 : List ℕ) :
    Nat.ofDigits 6 (l1 ++ l2) = Nat.ofDigits 6 l1 + 6 ^ l1.length * Nat.ofDigits 6 l2 := by
  induction l1 with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ]
    ring

private lemma ofDigits_replicate_five (m : ℕ) :
    Nat.ofDigits 6 (List.replicate m 5) + 1 = 6 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private lemma ofDigits_map_five_sub (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 5) :
    Nat.ofDigits 6 (l.map (5 - ·)) + Nat.ofDigits 6 l + 1 = 6 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ 5 := hl a (by simp)
    have hl' : ∀ d ∈ l, d ≤ 5 := fun d hd => hl d (by simp [hd])
    have hrec := ih hl'
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private lemma ofDigits_low_add (d0 : ℕ) (rest : List ℕ) (hd0 : 1 ≤ d0 ∧ d0 ≤ 5)
    (hrest : ∀ d ∈ rest, d ≤ 5) :
    Nat.ofDigits 6 ((6 - d0) :: rest.map (5 - ·)) + Nat.ofDigits 6 (d0 :: rest) =
      6 ^ (rest.length + 1) := by
  have hm := ofDigits_map_five_sub rest hrest
  simp only [Nat.ofDigits_cons, pow_succ]
  omega

private lemma ofDigits_kapDigitsOfDs {n : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hlen : 2 * ds.length ≤ n) (hb : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 5) :
    Nat.ofDigits 6 (kapDigitsOfDs n ds) + Nat.ofDigits 6 ds =
      6 ^ (n - ds.length) * Nat.ofDigits 6 ds.reverse := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d0 rest =>
    set k := rest.length + 1
    have hlen' : 2 * k ≤ n := by simpa [k] using hlen
    have hd0 : 1 ≤ d0 ∧ d0 ≤ 5 := hb d0 (by simp)
    have hrest : ∀ d ∈ rest, d ≤ 5 := fun d hd => (hb d (by simp [hd])).2
    have hlast_mem : (d0 :: rest).getLast (by simp) ∈ d0 :: rest := List.getLast_mem _
    have hlast_pos : 1 ≤ (d0 :: rest).getLast (by simp) := (hb _ hlast_mem).1
    have hrev : (d0 :: rest).reverse =
        (d0 :: rest).getLast (by simp) :: (d0 :: rest).dropLast.reverse := by
      have hdl := List.dropLast_append_getLast (show (d0 :: rest) ≠ [] by simp)
      conv_lhs => rw [← hdl]
      simp [List.reverse_append]
    have hlow := ofDigits_low_add d0 rest hd0 hrest
    have hmid := ofDigits_replicate_five (n - 2 * k)
    have hpow : 6 ^ k * 6 ^ (n - 2 * k) = 6 ^ (n - k) := by
      rw [← pow_add, show k + (n - 2 * k) = n - k by omega]
    have hlowlen : ((6 - d0) :: rest.map (5 - ·)).length = k := by simp [k]
    have hlmlen : (((6 - d0) :: rest.map (5 - ·)) ++ List.replicate (n - 2 * k) 5).length =
        n - k := by
      simp [k]; omega
    unfold kapDigitsOfDs
    rw [ofDigits_append, ofDigits_append, hlowlen, hlmlen, hrev, Nat.ofDigits_cons,
      Nat.ofDigits_cons]
    have h1 : 6 ^ k * (Nat.ofDigits 6 (List.replicate (n - 2 * k) 5) + 1) = 6 ^ (n - k) := by
      rw [hmid, hpow]
    have h2 : (d0 :: rest).getLast (by simp) =
        ((d0 :: rest).getLast (by simp) - 1) + 1 := by omega
    calc
      Nat.ofDigits 6 ((6 - d0) :: rest.map (5 - ·)) +
          6 ^ k * Nat.ofDigits 6 (List.replicate (n - 2 * k) 5) +
          6 ^ (n - k) * ((d0 :: rest).getLast (by simp) - 1 +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) +
          Nat.ofDigits 6 (d0 :: rest)
        = (Nat.ofDigits 6 ((6 - d0) :: rest.map (5 - ·)) + Nat.ofDigits 6 (d0 :: rest)) +
          6 ^ k * Nat.ofDigits 6 (List.replicate (n - 2 * k) 5) +
          6 ^ (n - k) * ((d0 :: rest).getLast (by simp) - 1 +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by ring
      _ = 6 ^ k + 6 ^ k * Nat.ofDigits 6 (List.replicate (n - 2 * k) 5) +
          6 ^ (n - k) * ((d0 :: rest).getLast (by simp) - 1 +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by rw [hlow]
      _ = 6 ^ k * (Nat.ofDigits 6 (List.replicate (n - 2 * k) 5) + 1) +
          6 ^ (n - k) * ((d0 :: rest).getLast (by simp) - 1 +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by ring
      _ = 6 ^ (n - k) + 6 ^ (n - k) * ((d0 :: rest).getLast (by simp) - 1 +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by rw [h1]
      _ = 6 ^ (n - k) * ((((d0 :: rest).getLast (by simp) - 1) + 1) +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by ring
      _ = 6 ^ (n - k) * ((d0 :: rest).getLast (by simp) +
            6 * Nat.ofDigits 6 (d0 :: rest).dropLast.reverse) := by rw [← h2]

private lemma kapDigits_length {n : ℕ} {t : Tup} (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n) :
    (kapDigits n t).length = n := by
  unfold kapDigits
  have hdl : (deltasList t).length = tupSum t := deltasList_length t
  generalize hds : deltasList t = ds at hdl ⊢
  cases ds with
  | nil => simp at hdl; omega
  | cons d0 rest =>
    simp only [kapDigitsOfDs, List.length_append, List.length_cons, List.length_map,
      List.length_replicate, List.length_reverse, List.length_dropLast]
    simp only [List.length_cons] at hdl
    omega

private lemma kapDigits_lt_six {n : ℕ} {t : Tup} :
    ∀ d ∈ kapDigits n t, d < 6 := by
  unfold kapDigits
  have hb : ∀ d ∈ deltasList t, 1 ≤ d ∧ d ≤ 5 := fun _ h => mem_deltasList_bounds h
  generalize hds : deltasList t = ds at hb ⊢
  cases ds with
  | nil => simp [kapDigitsOfDs]
  | cons d0 rest =>
    intro d hd
    simp only [kapDigitsOfDs, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate,
      List.mem_reverse] at hd
    rcases hd with (((rfl | ⟨x, _, rfl⟩) | ⟨_, rfl⟩) | (rfl | hx))
    · have := hb d0 (by simp); omega
    · omega
    · omega
    · have := hb _ (List.getLast_mem (show d0 :: rest ≠ [] by simp)); omega
    · have hmem : d ∈ d0 :: rest := List.dropLast_subset _ hx
      have := hb d hmem; omega

private lemma kapDigits_getLast_ne_zero {n : ℕ} {t : Tup} (hv : validTup n t) :
    ∀ (hne : kapDigits n t ≠ []), (kapDigits n t).getLast hne ≠ 0 := by
  rcases hv with ⟨hk, h2k, hk1⟩
  unfold kapDigits
  have hdl : (deltasList t).length = tupSum t := deltasList_length t
  have hb : ∀ d ∈ deltasList t, 1 ≤ d ∧ d ≤ 5 := fun _ h => mem_deltasList_bounds h
  have hlo := deltasList_getLast? hk
  generalize hds : deltasList t = ds at hdl hb hlo ⊢
  cases ds with
  | nil => simp at hdl; omega
  | cons d0 rest =>
    intro hne
    simp only [kapDigitsOfDs]
    have hne2 : ((d0 :: rest).getLast (by simp) - 1) :: (d0 :: rest).dropLast.reverse ≠ [] :=
      List.cons_ne_nil _ _
    rw [List.getLast_append_of_ne_nil _ hne2]
    cases rest with
    | nil =>
      simp only [List.dropLast, List.reverse_nil, List.getLast_singleton]
      have hsum1 : tupSum t = 1 := by simpa using hdl.symm
      have ht1 : t.2.2.2.2 = 0 := hk1 hsum1
      have hd0 : d0 = loOf t := by simpa using hlo
      have hlo2 : 2 ≤ loOf t := by
        unfold loOf; simp [ht1]; split_ifs <;> omega
      omega
    | cons d1 rest' =>
      have hdlne : (d0 :: d1 :: rest').dropLast.reverse ≠ [] := by simp
      rw [List.getLast_cons hdlne]
      have hfirst : (d0 :: d1 :: rest').dropLast.reverse.getLast hdlne = d0 := by
        rw [List.getLast_reverse]
        simp [List.dropLast_cons_of_ne_nil]
      rw [hfirst]
      have := hb d0 (by simp); omega

private lemma digits_kapVal {n : ℕ} {t : Tup} (hv : validTup n t) :
    Nat.digits 6 (kapVal n t) = kapDigits n t := by
  unfold kapVal
  exact Nat.digits_ofDigits 6 (by decide) (kapDigits n t) kapDigits_lt_six
    (kapDigits_getLast_ne_zero hv)

private lemma numDigits_kapVal {n : ℕ} {t : Tup} (hv : validTup n t) :
    numDigits (kapVal n t) = n := by
  have hdig := digits_kapVal hv
  have hlen := kapDigits_length hv.1 hv.2.1
  have hne : kapVal n t ≠ 0 := by
    intro h0
    rw [h0, Nat.digits_zero] at hdig
    have : (kapDigits n t).length = 0 := by rw [← hdig]; rfl
    have := hv.1; have := hv.2.1; omega
  simp [numDigits, hne, hdig, hlen]

private lemma kapVal_lt_pow_of_invalid {n : ℕ} {t : Tup} (h2n : 2 ≤ n)
    (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n) (hbad : ¬ validTup n t) :
    numDigits (kapVal n t) < n := by
  have h1 : tupSum t = 1 ∧ t.2.2.2.2 ≠ 0 := by
    unfold validTup at hbad; push Not at hbad; exact hbad hk h2k
  have ht : t = (0, 0, 0, 0, 1) := by
    rcases t with ⟨t5, t4, t3, t2, t1⟩
    simp only [tupSum] at h1
    ext <;> dsimp only <;> omega
  subst ht
  have hkd : kapDigits n (0, 0, 0, 0, 1) =
      (5 :: List.replicate (n - 2) 5) ++ [0] := by
    simp [kapDigits, deltasList, kapDigitsOfDs]
  have hkv : kapVal n (0, 0, 0, 0, 1) = Nat.ofDigits 6 (List.replicate (n - 1) 5) := by
    unfold kapVal
    rw [hkd, ofDigits_append]
    simp
    congr 1
    have : n - 2 + 1 = n - 1 := by omega
    rw [← this, List.replicate_succ]
  have hlt : kapVal n (0, 0, 0, 0, 1) < 6 ^ (n - 1) := by
    rw [hkv]
    have := ofDigits_replicate_five (n - 1)
    omega
  by_cases h0 : kapVal n (0, 0, 0, 0, 1) = 0
  · simp [numDigits, h0]; omega
  · simp only [numDigits, h0, ↓reduceIte]
    have hlen : (Nat.digits 6 (kapVal n (0, 0, 0, 0, 1))).length ≤ n - 1 := by
      rw [Nat.length_digits 6 _ (by decide) h0]
      have : Nat.log 6 (kapVal n (0, 0, 0, 0, 1)) < n - 1 :=
        Nat.log_lt_of_lt_pow h0 hlt
      omega
    omega

private lemma kapDigits_getD_low {n : ℕ} {t : Tup} (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n)
    {j : ℕ} (hj : j < n / 2) :
    (kapDigits n t).getD j 0 =
      (if j = 0 then 6 else 5) - (deltasList t).getD j 0 := by
  unfold kapDigits
  have hdl : (deltasList t).length = tupSum t := deltasList_length t
  generalize hds : deltasList t = ds at hdl ⊢
  cases ds with
  | nil => simp at hdl; omega
  | cons d0 rest =>
    set k := rest.length + 1
    have hlowlen : ((6 - d0) :: rest.map (5 - ·)).length = k := by simp [k]
    have hjk : j < k + (n - 2 * k) := by
      simp only [List.length_cons] at hdl; omega
    unfold kapDigitsOfDs
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    by_cases h1 : j < k
    · rw [List.getElem?_append_left (by omega)]
      cases j with
      | zero => simp
      | succ j' =>
        have hj' : j' < rest.length := by omega
        simp [hj']
    · rw [List.getElem?_append_right (by omega)]
      have hj2 : j - k < n - 2 * (rest.length + 1) := by omega
      have hnone : (d0 :: rest)[j]? = none := List.getElem?_eq_none (by simp; omega)
      have hjne : j ≠ 0 := by omega
      simp [hlowlen, hj2, List.getD_eq_getElem?_getD, hnone, hjne]

private lemma kapVal_inj {n : ℕ} {t1 t2 : Tup} (h1 : validTup n t1) (h2 : validTup n t2)
    (heq : kapVal n t1 = kapVal n t2) : t1 = t2 := by
  have hd : kapDigits n t1 = kapDigits n t2 := by
    rw [← digits_kapVal h1, ← digits_kapVal h2, heq]
  have hget : ∀ j < n / 2, (deltasList t1).getD j 0 = (deltasList t2).getD j 0 := by
    intro j hj
    have hg1 := kapDigits_getD_low h1.1 h1.2.1 hj
    have hg2 := kapDigits_getD_low h2.1 h2.2.1 hj
    rw [hd] at hg1
    have hb1 : (deltasList t1).getD j 0 ≤ 5 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : (deltasList t1)[j]? with
      | none => simp
      | some d =>
        have := mem_deltasList_bounds (List.mem_of_getElem? h); simp; omega
    have hb2 : (deltasList t2).getD j 0 ≤ 5 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : (deltasList t2)[j]? with
      | none => simp
      | some d =>
        have := mem_deltasList_bounds (List.mem_of_getElem? h); simp; omega
    split_ifs at hg1 hg2 <;> omega
  have hpad : deltasList t1 ++ List.replicate (n / 2 - tupSum t1) 0 =
      deltasList t2 ++ List.replicate (n / 2 - tupSum t2) 0 := by
    apply List.ext_getElem
    · simp [deltasList_length]; have := h1.2.1; have := h2.2.1; omega
    · intro j hj1 hj2
      have hjm : j < n / 2 := by
        simp [deltasList_length] at hj1; have := h1.2.1; omega
      have h := hget j hjm
      have he1 : (deltasList t1 ++ List.replicate (n / 2 - tupSum t1) 0)[j] =
          (deltasList t1).getD j 0 := by
        by_cases hlt : j < (deltasList t1).length
        · rw [List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
        · rw [List.getElem_append_right (by omega), List.getElem_replicate,
            List.getD_eq_default _ _ (by omega)]
      have he2 : (deltasList t2 ++ List.replicate (n / 2 - tupSum t2) 0)[j] =
          (deltasList t2).getD j 0 := by
        by_cases hlt : j < (deltasList t2).length
        · rw [List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
        · rw [List.getElem_append_right (by omega), List.getElem_replicate,
            List.getD_eq_default _ _ (by omega)]
      rw [he1, he2, h]
  have hc : ∀ d, 1 ≤ d → (deltasList t1).count d = (deltasList t2).count d := by
    intro d hd1
    have h := congrArg (List.count d) hpad
    simp only [List.count_append, List.count_replicate] at h
    have h0 : (0 == d) = false := by simp; omega
    simpa [h0] using h
  rcases t1 with ⟨a5, a4, a3, a2, a1⟩
  rcases t2 with ⟨b5, b4, b3, b2, b1⟩
  have h5 := hc 5 (by omega); have h4 := hc 4 (by omega); have h3 := hc 3 (by omega)
  have h2' := hc 2 (by omega); have h1' := hc 1 (by omega)
  simp only [deltasList_count] at h5 h4 h3 h2' h1'
  norm_num at h5 h4 h3 h2' h1'
  simp [h5, h4, h3, h2', h1']

private def diffsOf (L : List ℕ) : List ℕ :=
  List.zipWith (· - ·) (L.drop (L.length - L.length / 2)).reverse (L.take (L.length / 2))

private def diffTupOfList (L : List ℕ) : Tup :=
  let ds := diffsOf L
  (ds.count 5, ds.count 4, ds.count 3, ds.count 2, ds.count 1)

private def diffTup (x : ℕ) : Tup :=
  diffTupOfList ((Nat.digits 6 x).insertionSort (· ≤ ·))

private lemma ofDigits_zipWith_sub {a b : List ℕ} (hlen : a.length = b.length)
    (hle : ∀ i (hi : i < a.length), b[i]'(by omega) ≤ a[i]) :
    Nat.ofDigits 6 (List.zipWith (· - ·) a b) + Nat.ofDigits 6 b = Nat.ofDigits 6 a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x a ih =>
    cases b with
    | nil => simp at hlen
    | cons y b =>
      have h0 : y ≤ x := hle 0 (by simp)
      have hrec := ih (by simpa using hlen) (fun i hi => hle (i + 1) (by simpa using hi))
      simp only [List.zipWith_cons_cons, Nat.ofDigits_cons]
      omega

private lemma diffsOf_sorted_eq {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hlt : ∀ d ∈ L, d < 6) :
    diffsOf L = deltasList (diffTupOfList L) ++
      List.replicate (L.length / 2 - tupSum (diffTupOfList L)) 0 := by
  set ds := diffsOf L
  have hlen : ds.length = L.length / 2 := by
    simp [ds, diffsOf]; omega
  have hget : ∀ j (hj : j < L.length / 2),
      ds[j]'(by omega) = L[L.length - 1 - j]'(by omega) - L[j]'(by omega) := by
    intro j hj
    simp only [ds, diffsOf, List.getElem_zipWith, List.getElem_reverse, List.getElem_drop,
      List.getElem_take]
    congr 1; congr 1
    simp; omega
  have hanti : ds.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget i (by omega), hget j (by omega)]
    have h1 : L[i]'(by omega) ≤ L[j]'(by omega) :=
      List.pairwise_iff_getElem.mp hsort i j (by omega) (by omega) hij
    have h2 : L[L.length - 1 - j]'(by omega) ≤ L[L.length - 1 - i]'(by omega) :=
      List.pairwise_iff_getElem.mp hsort (L.length - 1 - j) (L.length - 1 - i)
        (by omega) (by omega) (by omega)
    omega
  have hbd : ∀ d ∈ ds, d ≤ 5 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    rw [hget j (by omega)]
    have := hlt _ (List.getElem_mem (n := L.length - 1 - j) (by omega)); omega
  set rhs := deltasList (diffTupOfList L) ++
    List.replicate (L.length / 2 - tupSum (diffTupOfList L)) 0
  have hrhs_anti : rhs.Pairwise (· ≥ ·) := by
    simp only [rhs, deltasList, List.append_assoc, List.pairwise_append, List.pairwise_replicate,
      List.mem_append, List.mem_replicate]
    refine ⟨Or.inr le_rfl, ?_, ?_⟩
    · refine ⟨Or.inr le_rfl, ?_, ?_⟩
      · refine ⟨Or.inr le_rfl, ?_, ?_⟩
        · refine ⟨Or.inr le_rfl, ?_, ?_⟩
          · refine ⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩
            intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; omega
          · intro a ha b hb
            rcases ha with ⟨_, rfl⟩
            rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · intro a ha b hb
          rcases ha with ⟨_, rfl⟩
          rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      · intro a ha b hb
        rcases ha with ⟨_, rfl⟩
        rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb
      rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hsum_le : tupSum (diffTupOfList L) + ds.count 0 = ds.length := by
    have hall : ds.count 0 + ds.count 1 + ds.count 2 + ds.count 3 + ds.count 4 + ds.count 5 =
        ds.length := by
      clear hanti hrhs_anti hlen hget
      revert hbd
      induction ds with
      | nil => intro _; simp
      | cons a l ih =>
        intro hbd
        have ha : a ≤ 5 := hbd a (by simp)
        have hrec := ih (fun d hd => hbd d (by simp [hd]))
        simp only [List.count_cons, List.length_cons, beq_iff_eq]
        rcases a with _ | _ | _ | _ | _ | _ | a <;> simp <;> omega
    simp only [tupSum, diffTupOfList, ds] at *
    omega
  have hperm : ds.Perm rhs := by
    rw [List.perm_iff_count]
    intro d
    simp only [rhs, List.count_append, deltasList_count, List.count_replicate, beq_iff_eq]
    by_cases h5 : d = 5
    · subst h5; simp [diffTupOfList, ds]
    · by_cases h4 : d = 4
      · subst h4; simp [diffTupOfList, ds]
      · by_cases h3 : d = 3
        · subst h3; simp [diffTupOfList, ds]
        · by_cases h2 : d = 2
          · subst h2; simp [diffTupOfList, ds]
          · by_cases h1 : d = 1
            · subst h1; simp [diffTupOfList, ds]
            · by_cases h0 : d = 0
              · subst h0; simp; omega
              · have hnot : d ∉ ds := fun hm => by have := hbd d hm; omega
                simp [h5, h4, h3, h2, h1, Ne.symm h0, List.count_eq_zero.mpr hnot]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h2 h1) hanti hrhs_anti

private lemma ofDigits_append_replicate_zero (l : List ℕ) (r : ℕ) :
    Nat.ofDigits 6 (l ++ List.replicate r 0) = Nat.ofDigits 6 l := by
  rw [ofDigits_append]
  have h0 : Nat.ofDigits 6 (List.replicate r 0) = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]
  simp [h0]

private lemma ofDigits_replicate_zero_append (r : ℕ) (l : List ℕ) :
    Nat.ofDigits 6 (List.replicate r 0 ++ l) = 6 ^ r * Nat.ofDigits 6 l := by
  rw [ofDigits_append]
  have h0 : Nat.ofDigits 6 (List.replicate r 0) = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]
  simp [h0]

private lemma kaprekar_eq_kapVal {n x : ℕ} (hn : 2 ≤ n) (hnd : numDigits x = n)
    (hk : 1 ≤ tupSum (diffTup x)) :
    kaprekar x = kapVal n (diffTup x) := by
  have hx0 : x ≠ 0 := by intro h; subst h; simp [numDigits] at hnd; omega
  set asc := (Nat.digits 6 x).insertionSort (· ≤ ·)
  have hlen : asc.length = n := by
    simp only [asc, List.length_insertionSort]
    simpa [numDigits, hx0] using hnd
  have hsort : asc.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlt : ∀ d ∈ asc, d < 6 := fun d hd =>
    Nat.digits_lt_base (by decide) ((List.perm_insertionSort _ _).mem_iff.mp hd)
  set m := n / 2
  set L := asc.take m
  set M := (asc.drop m).take (n - 2 * m)
  set R := asc.drop (n - m)
  have hLlen : L.length = m := by simp [L, hlen]; omega
  have hMlen : M.length = n - 2 * m := by simp [M, hlen]; omega
  have hRlen : R.length = m := by simp [R, hlen]; omega
  have hasc : asc = L ++ M ++ R := by
    have h1 : asc = L ++ asc.drop m := (List.take_append_drop m asc).symm
    have h2 : asc.drop m = M ++ (asc.drop m).drop (n - 2 * m) :=
      (List.take_append_drop (n - 2 * m) _).symm
    have h3 : (asc.drop m).drop (n - 2 * m) = R := by
      simp [R, List.drop_drop, show m + (n - 2 * m) = n - m by omega]
    rw [h1, h2, h3, List.append_assoc]
  have hMrev : M.reverse = M := by
    have hle1 : M.length ≤ 1 := by omega
    cases hM : M with
    | nil => rfl
    | cons a l =>
      cases l with
      | nil => rfl
      | cons _ _ => simp [hM] at hle1
  have hrev : asc.reverse = R.reverse ++ M ++ L.reverse := by
    conv_lhs => rw [hasc]
    simp [List.reverse_append, hMrev, List.append_assoc]
  have hdiffs : diffsOf asc = List.zipWith (· - ·) R.reverse L := by
    simp [diffsOf, hlen, R, L, m]
  have hle1 : ∀ i (hi : i < R.reverse.length), L[i]'(by simp [hLlen, hRlen] at hi ⊢; omega) ≤ R.reverse[i] := by
    intro i hi
    have him : i < m := by simpa [hRlen] using hi
    simp only [L, R, List.getElem_take, List.getElem_reverse, List.getElem_drop, hRlen]
    exact List.pairwise_iff_getElem.mp hsort i (n - m + (m - 1 - i))
      (by omega) (by omega) (by omega)
  have hle2 : ∀ i (hi : i < R.length), L.reverse[i]'(by simp [hLlen, hRlen] at hi ⊢; omega) ≤ R[i] := by
    intro i hi
    have him : i < m := by simpa [hRlen] using hi
    simp only [L, R, List.getElem_reverse, List.getElem_take, List.getElem_drop, hLlen]
    exact List.pairwise_iff_getElem.mp hsort (m - 1 - i) (n - m + i)
      (by omega) (by omega) (by omega)
  have hz1 := ofDigits_zipWith_sub (by simp [hRlen, hLlen]) hle1
  have hz2 := ofDigits_zipWith_sub (by simp [hRlen, hLlen]) hle2
  have hzip_rev : (List.zipWith (· - ·) R.reverse L).reverse =
      List.zipWith (· - ·) R L.reverse := by
    rw [List.reverse_zipWith (by simp [hRlen, hLlen]), List.reverse_reverse]
  rw [← hzip_rev] at hz2
  have hkap_eq : Nat.ofDigits 6 asc + Nat.ofDigits 6 (diffsOf asc) =
      Nat.ofDigits 6 asc.reverse + 6 ^ (n - m) * Nat.ofDigits 6 (diffsOf asc).reverse := by
    rw [hdiffs]
    have hasc_od : Nat.ofDigits 6 asc =
        Nat.ofDigits 6 L + 6 ^ m * Nat.ofDigits 6 M + 6 ^ (n - m) * Nat.ofDigits 6 R := by
      conv_lhs => rw [hasc]
      rw [ofDigits_append, ofDigits_append]
      simp only [List.length_append, hLlen, hMlen]
      rw [show m + (n - 2 * m) = n - m by omega]
    have hrev_od : Nat.ofDigits 6 asc.reverse =
        Nat.ofDigits 6 R.reverse + 6 ^ m * Nat.ofDigits 6 M +
          6 ^ (n - m) * Nat.ofDigits 6 L.reverse := by
      conv_lhs => rw [hrev]
      rw [ofDigits_append, ofDigits_append]
      simp only [List.length_append, List.length_reverse, hRlen, hMlen]
      rw [show m + (n - 2 * m) = n - m by omega]
    rw [hasc_od, hrev_od]
    have : 6 ^ (n - m) * Nat.ofDigits 6 R =
        6 ^ (n - m) * Nat.ofDigits 6 (List.zipWith (· - ·) R.reverse L).reverse +
        6 ^ (n - m) * Nat.ofDigits 6 L.reverse := by
      rw [← hz2]; ring
    linarith
  have hds_eq := diffsOf_sorted_eq hsort hlt
  have ht : diffTup x = diffTupOfList asc := rfl
  have hk_le : tupSum (diffTup x) ≤ m := by
    have h := congrArg List.length hds_eq
    simp only [diffsOf, List.length_zipWith, List.length_reverse, List.length_drop,
      List.length_take, List.length_append, deltasList_length, List.length_replicate, hlen] at h
    have : min (n - (n - m)) m = m := by omega
    rw [← ht] at h; omega
  have hof1 : Nat.ofDigits 6 (diffsOf asc) = Nat.ofDigits 6 (deltasList (diffTup x)) := by
    rw [hds_eq, ← ht, ofDigits_append_replicate_zero]
  have hof2 : 6 ^ (n - m) * Nat.ofDigits 6 (diffsOf asc).reverse =
      6 ^ (n - tupSum (diffTup x)) * Nat.ofDigits 6 (deltasList (diffTup x)).reverse := by
    rw [hds_eq, ← ht, List.reverse_append, List.reverse_replicate,
      ofDigits_replicate_zero_append, ← mul_assoc, ← pow_add, hlen]
    congr 2; omega
  have hkd := ofDigits_kapDigitsOfDs (n := n)
    (show deltasList (diffTup x) ≠ [] by intro h; have := deltasList_length (diffTup x); rw [h] at this; simp at this; omega)
    (by rw [deltasList_length]; omega)
    (fun _ hd => mem_deltasList_bounds hd)
  rw [deltasList_length] at hkd
  have hadd : Nat.ofDigits 6 asc =
      Nat.ofDigits 6 asc.reverse + kapVal n (diffTup x) := by
    unfold kapVal kapDigits
    rw [hof1, hof2] at hkap_eq
    omega
  change Nat.ofDigits 6 asc - Nat.ofDigits 6 asc.reverse = kapVal n (diffTup x)
  rw [hadd, Nat.add_sub_cancel_left]

private lemma kaprekar_eq_zero_of_tupSum_zero {n x : ℕ} (hn : 2 ≤ n) (hnd : numDigits x = n)
    (hk0 : tupSum (diffTup x) = 0) : kaprekar x = 0 := by
  have hx0 : x ≠ 0 := by intro h; subst h; simp [numDigits] at hnd; omega
  set asc := (Nat.digits 6 x).insertionSort (· ≤ ·)
  have hlen : asc.length = n := by
    simp only [asc, List.length_insertionSort]
    simpa [numDigits, hx0] using hnd
  have hsort : asc.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlt : ∀ d ∈ asc, d < 6 := fun d hd =>
    Nat.digits_lt_base (by decide) ((List.perm_insertionSort _ _).mem_iff.mp hd)
  have hds_eq := diffsOf_sorted_eq hsort hlt
  have hdel : deltasList (diffTupOfList asc) = [] := by
    have : (deltasList (diffTupOfList asc)).length = 0 := by
      rw [deltasList_length]; exact hk0
    exact List.eq_nil_of_length_eq_zero this
  rw [hdel, List.nil_append] at hds_eq
  have hrev_eq : asc.reverse = asc := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hlen' : asc.length = n := hlen
    have hj_eq : ∀ j (hj : j < n / 2), asc[n - 1 - j]'(by omega) = asc[j]'(by omega) := by
      intro j hj
      have h0 : (diffsOf asc)[j]'(by simp [diffsOf, hlen]; omega) = 0 := by
        simp [hds_eq]
      simp only [diffsOf, List.getElem_zipWith, List.getElem_reverse, List.getElem_drop,
        List.getElem_take, List.length_drop, hlen] at h0
      have hle : asc[j]'(by omega) ≤ asc[n - 1 - j]'(by omega) :=
        List.pairwise_iff_getElem.mp hsort j (n - 1 - j) (by omega) (by omega) (by omega)
      have hidx : n - n / 2 + (n - (n - n / 2) - 1 - j) = n - 1 - j := by omega
      simp only [hidx] at h0
      omega
    rw [List.getElem_reverse]
    by_cases h1 : i < n / 2
    · simpa [hlen] using hj_eq i h1
    · by_cases h2 : n - 1 - i < n / 2
      · have := hj_eq (n - 1 - i) h2
        have hidx : n - 1 - (n - 1 - i) = i := by omega
        simpa [hlen, hidx] using this.symm
      · have : asc.length - 1 - i = i := by omega
        simp [this]
  change Nat.ofDigits 6 asc - Nat.ofDigits 6 asc.reverse = 0
  rw [hrev_eq, Nat.sub_self]

/-! ### Section 2: Digit-count formulas and interval-overlap `pairCounts` -/

private def fastCount (n : ℕ) (t : Tup) (d : ℕ) : ℕ :=
  let k := tupSum t
  let hi := hiOf t
  let lo := loOf t
  let t5 := t.1
  let B := t.2.2.2.2 + t.2.1
  let C := t.2.2.2.1 + t.2.2.1
  match d with
  | 0 => t5 + (if lo = 1 then 1 else 0) - (if hi = 5 then 1 else 0)
  | 1 => B + (if hi = 5 then 1 else 0) + (if lo = 2 then 1 else 0) -
      (if hi = 4 then 1 else 0) - (if lo = 1 then 1 else 0)
  | 2 => C + (if hi = 4 then 1 else 0) + (if lo = 3 then 1 else 0) -
      (if hi = 3 then 1 else 0) - (if lo = 2 then 1 else 0)
  | 3 => C + (if hi = 3 then 1 else 0) + (if lo = 4 then 1 else 0) -
      (if hi = 2 then 1 else 0) - (if lo = 3 then 1 else 0)
  | 4 => B + (if hi = 2 then 1 else 0) + (if lo = 5 then 1 else 0) -
      (if hi = 1 then 1 else 0) - (if lo = 4 then 1 else 0)
  | 5 => (n - 2 * k) + t5 + (if hi = 1 then 1 else 0) - (if lo = 5 then 1 else 0)
  | _ => 0

private lemma count_map_five_sub (t : Tup) (d : ℕ) :
    ((deltasList t).map (5 - ·)).count d =
      if d = 0 then t.1 else if d = 1 then t.2.1 else if d = 2 then t.2.2.1
      else if d = 3 then t.2.2.2.1 else if d = 4 then t.2.2.2.2 else 0 := by
  simp only [deltasList, List.map_append, List.map_replicate, List.count_append,
    List.count_replicate, beq_iff_eq]
  rcases d with _ | _ | _ | _ | _ | _ | d <;> simp

private lemma kapDigits_count {n : ℕ} {t : Tup} (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n)
    (d : ℕ) : (kapDigits n t).count d = fastCount n t d := by
  have hhd := deltasList_head? hk
  have hgl := deltasList_getLast? hk
  have hdl := deltasList_length t
  have hcnt := deltasList_count t
  have hmcnt := count_map_five_sub t
  unfold kapDigits
  generalize hds : deltasList t = ds at hhd hgl hdl hcnt hmcnt ⊢
  cases ds with
  | nil => simp at hdl; omega
  | cons d0 rest =>
    have hd0 : d0 = hiOf t := by simpa using hhd
    have hlo : (d0 :: rest).getLast (by simp) = loOf t := by
      rw [List.getLast?_eq_some_getLast (by simp)] at hgl
      exact Option.some.inj hgl
    have hlen : rest.length + 1 = tupSum t := by simpa using hdl
    have hmap_eq : (rest.map (5 - ·)).count d + (if (5 - d0) = d then 1 else 0) =
        ((d0 :: rest).map (5 - ·)).count d := by
      simp [List.count_cons, beq_iff_eq]
    have hdrop_eq : (d0 :: rest).dropLast.reverse.count d + (if loOf t = d then 1 else 0) =
        (d0 :: rest).count d := by
      have h1 := List.dropLast_append_getLast (show d0 :: rest ≠ [] by simp)
      have h2 := congrArg (List.count d) h1
      simp only [List.count_append, List.count_singleton, hlo] at h2
      simpa [beq_iff_eq, List.count_reverse] using h2
    have htot : (kapDigitsOfDs n (d0 :: rest)).count d +
        (if 5 - hiOf t = d then 1 else 0) + (if loOf t = d then 1 else 0) =
        ((d0 :: rest).map (5 - ·)).count d + (if 6 - hiOf t = d then 1 else 0) +
        (if 5 = d then n - 2 * tupSum t else 0) +
        (d0 :: rest).count d + (if loOf t - 1 = d then 1 else 0) := by
      simp only [kapDigitsOfDs, List.count_append, List.count_cons, List.count_replicate,
        hlo, hlen, ← hd0, beq_iff_eq]
      simp only [List.count_cons, beq_iff_eq] at hdrop_eq
      linarith [hmap_eq, hdrop_eq]
    rw [hmcnt d, hcnt d] at htot
    clear hhd hgl hdl hcnt hmcnt hmap_eq hdrop_eq hd0 hlo hlen hds
    rcases t with ⟨t5, t4, t3, t2, t1⟩
    by_cases h5 : t5 > 0 <;> by_cases h4 : t4 > 0 <;> by_cases h3 : t3 > 0 <;>
      by_cases h2 : t2 > 0 <;> by_cases h1 : t1 > 0
    all_goals (
      simp only [fastCount, hiOf, loOf, tupSum, h5, h4, h3, h2, h1, ↓reduceIte] at hk h2k htot ⊢
      rcases d with _ | _ | _ | _ | _ | _ | d' <;> (simp at htot ⊢; omega))

private def ovI (a b c d m : ℕ) : ℕ :=
  min (min b m) (min d m) - max (min a m) (min c m)

private def pairCounts (c0 c1 c2 c3 c4 c5 m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let l0 := 0
  let l1 := c0
  let l2 := l1 + c1
  let l3 := l2 + c2
  let l4 := l3 + c3
  let l5 := l4 + c4
  let l6 := l5 + c5
  let h0 := 0
  let h1 := c5
  let h2 := h1 + c4
  let h3 := h2 + c3
  let h4 := h3 + c2
  let h5 := h4 + c1
  let h6 := h5 + c0
  let out5 := ovI l0 l1 h0 h1 m
  let out4 := ovI l0 l1 h1 h2 m + ovI l1 l2 h0 h1 m
  let out3 := ovI l0 l1 h2 h3 m + ovI l1 l2 h1 h2 m + ovI l2 l3 h0 h1 m
  let out2 := ovI l0 l1 h3 h4 m + ovI l1 l2 h2 h3 m + ovI l2 l3 h1 h2 m + ovI l3 l4 h0 h1 m
  let out1 := ovI l0 l1 h4 h5 m + ovI l1 l2 h3 h4 m + ovI l2 l3 h2 h3 m +
    ovI l3 l4 h1 h2 m + ovI l4 l5 h0 h1 m
  let out0 := ovI l0 l1 h5 h6 m + ovI l1 l2 h4 h5 m + ovI l2 l3 h3 h4 m +
    ovI l3 l4 h2 h3 m + ovI l4 l5 h1 h2 m + ovI l5 l6 h0 h1 m
  (out5, out4, out3, out2, out1, out0)

private def nextT (n : ℕ) (t : Tup) : Tup :=
  let p := pairCounts (fastCount n t 0) (fastCount n t 1) (fastCount n t 2)
    (fastCount n t 3) (fastCount n t 4) (fastCount n t 5) (n / 2)
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)

private def canonList (c0 c1 c2 c3 c4 c5 : ℕ) : List ℕ :=
  List.replicate c0 0 ++ List.replicate c1 1 ++ List.replicate c2 2 ++
    List.replicate c3 3 ++ List.replicate c4 4 ++ List.replicate c5 5

private lemma sorted_eq_canonList {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hlt : ∀ d ∈ L, d < 6) :
    L = canonList (L.count 0) (L.count 1) (L.count 2) (L.count 3) (L.count 4) (L.count 5) := by
  have hcsort : (canonList (L.count 0) (L.count 1) (L.count 2) (L.count 3)
      (L.count 4) (L.count 5)).Pairwise (· ≤ ·) := by
    simp only [canonList, List.append_assoc, List.pairwise_append, List.pairwise_replicate,
      List.mem_append, List.mem_replicate]
    refine ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl,
      ⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hperm : L.Perm (canonList (L.count 0) (L.count 1) (L.count 2) (L.count 3)
      (L.count 4) (L.count 5)) := by
    rw [List.perm_iff_count]
    intro d
    simp only [canonList, List.count_append, List.count_replicate]
    rcases d with _ | _ | _ | _ | _ | _ | d'
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · have hnot : d' + 6 ∉ L := fun hm => by have := hlt _ hm; omega
      simp [List.count_eq_zero.mpr hnot]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) hsort hcsort

private lemma canonList_getElem_iff (c0 c1 c2 c3 c4 c5 : ℕ) {p : ℕ}
    (hp : p < c0 + c1 + c2 + c3 + c4 + c5) :
    let S := canonList c0 c1 c2 c3 c4 c5
    have hlen : S.length = c0 + c1 + c2 + c3 + c4 + c5 := by
      simp [S, canonList, Nat.add_assoc]
    (S[p]'(by omega) = 0 ↔ p < c0) ∧
    (S[p]'(by omega) = 1 ↔ c0 ≤ p ∧ p < c0 + c1) ∧
    (S[p]'(by omega) = 2 ↔ c0 + c1 ≤ p ∧ p < c0 + c1 + c2) ∧
    (S[p]'(by omega) = 3 ↔ c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3) ∧
    (S[p]'(by omega) = 4 ↔ c0 + c1 + c2 + c3 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4) ∧
    (S[p]'(by omega) = 5 ↔ c0 + c1 + c2 + c3 + c4 ≤ p) := by
  intro S hlen
  have hval : S[p]'(by omega) =
      if p < c0 then 0
      else if p < c0 + c1 then 1
      else if p < c0 + c1 + c2 then 2
      else if p < c0 + c1 + c2 + c3 then 3
      else if p < c0 + c1 + c2 + c3 + c4 then 4
      else 5 := by
    simp only [S, canonList]
    by_cases h0 : p < c0
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [h0]
    · by_cases h1 : p < c0 + c1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [h0, h1]
      · by_cases h2 : p < c0 + c1 + c2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_replicate]
          simp [h0, h1, h2]
        · by_cases h3 : p < c0 + c1 + c2 + c3
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            simp [h0, h1, h2, h3]
          · by_cases h4 : p < c0 + c1 + c2 + c3 + c4
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate]
              simp [h0, h1, h2, h3, h4]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
              simp [h0, h1, h2, h3, h4]
  split_ifs at hval
  all_goals (rw [hval]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (constructor <;> intro _ <;> omega))

private lemma filter_range_Ico_card (a b c d m : ℕ) :
    ((Finset.range m).filter (fun p => a ≤ p ∧ p < b ∧ c ≤ p ∧ p < d)).card =
      ovI a b c d m := by
  have heq : (Finset.range m).filter (fun p => a ≤ p ∧ p < b ∧ c ≤ p ∧ p < d) =
      Finset.Ico (max (min a m) (min c m)) (min (min b m) (min d m)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [heq, Nat.card_Ico]; rfl

private def lowC (c0 c1 c2 c3 c4 c5 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c0
  | 2 => c0 + c1
  | 3 => c0 + c1 + c2
  | 4 => c0 + c1 + c2 + c3
  | 5 => c0 + c1 + c2 + c3 + c4
  | _ => c0 + c1 + c2 + c3 + c4 + c5

private def highC (c0 c1 c2 c3 c4 c5 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c5
  | 2 => c5 + c4
  | 3 => c5 + c4 + c3
  | 4 => c5 + c4 + c3 + c2
  | 5 => c5 + c4 + c3 + c2 + c1
  | _ => c5 + c4 + c3 + c2 + c1 + c0

private lemma canonList_pair_card (c0 c1 c2 c3 c4 c5 i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let m := n / 2
    let S := canonList c0 c1 c2 c3 c4 c5
    ((Finset.range m).filter (fun q => S.getD q 0 = i ∧ S.getD (n - 1 - q) 0 = j)).card =
      ovI (lowC c0 c1 c2 c3 c4 c5 i) (lowC c0 c1 c2 c3 c4 c5 (i + 1))
          (highC c0 c1 c2 c3 c4 c5 (5 - j)) (highC c0 c1 c2 c3 c4 c5 (6 - j)) m := by
  intro n m S
  have hn : n = c0 + c1 + c2 + c3 + c4 + c5 := rfl
  have hm : m = n / 2 := rfl
  have hSlen : S.length = n := by simp [S, canonList, hn, Nat.add_assoc]
  rw [← filter_range_Ico_card]
  congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_range]
  have hlo : ∀ (hqm : q < m),
      S.getD q 0 = i ↔
        lowC c0 c1 c2 c3 c4 c5 i ≤ q ∧ q < lowC c0 c1 c2 c3 c4 c5 (i + 1) := by
    intro hqm
    have hq1 : q < n := by omega
    rw [List.getD_eq_getElem _ _ (by omega)]
    rcases canonList_getElem_iff c0 c1 c2 c3 c4 c5 (by omega) with ⟨a0, a1, a2, a3, a4, a5⟩
    rcases i with _ | _ | _ | _ | _ | _ | _
    · rw [a0]; simp only [lowC]; omega
    · rw [a1]; rfl
    · rw [a2]; rfl
    · rw [a3]; rfl
    · rw [a4]; rfl
    · rw [a5]; simp only [lowC]; omega
    · omega
  have hhi : ∀ (hqm : q < m),
      S.getD (n - 1 - q) 0 = j ↔
        highC c0 c1 c2 c3 c4 c5 (5 - j) ≤ q ∧ q < highC c0 c1 c2 c3 c4 c5 (6 - j) := by
    intro hqm
    have hq2 : n - 1 - q < n := by omega
    rw [List.getD_eq_getElem _ _ (by omega)]
    rcases canonList_getElem_iff c0 c1 c2 c3 c4 c5 (by omega) with ⟨b0, b1, b2, b3, b4, b5⟩
    rcases j with _ | _ | _ | _ | _ | _ | _
    · rw [b0]; simp [highC]; omega
    · rw [b1]; simp [highC]; omega
    · rw [b2]; simp [highC]; omega
    · rw [b3]; simp [highC]; omega
    · rw [b4]; simp [highC]; omega
    · rw [b5]; simp [highC]; omega
    · omega
  constructor
  · rintro ⟨hqm, h1, h2⟩
    exact ⟨hqm, (hlo hqm).mp h1 |>.1, (hlo hqm).mp h1 |>.2, (hhi hqm).mp h2 |>.1, (hhi hqm).mp h2 |>.2⟩
  · rintro ⟨hqm, ha, hb, hc, hd⟩
    exact ⟨hqm, (hlo hqm).mpr ⟨ha, hb⟩, (hhi hqm).mpr ⟨hc, hd⟩⟩

private lemma canonList_diffsOf_count (c0 c1 c2 c3 c4 c5 d : ℕ) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let m := n / 2
    let S := canonList c0 c1 c2 c3 c4 c5
    (diffsOf S).count d =
      ((Finset.range m).filter (fun j => S.getD (n - 1 - j) 0 - S.getD j 0 = d)).card := by
  intro n m S
  have hn : n = c0 + c1 + c2 + c3 + c4 + c5 := rfl
  have hm : m = n / 2 := rfl
  have hSlen : S.length = n := by simp [S, canonList, hn, Nat.add_assoc]
  have hds_eq : diffsOf S = (List.range m).map (fun j => S.getD (n - 1 - j) 0 - S.getD j 0) := by
    apply List.ext_getElem
    · simp [diffsOf, hSlen, hm]; omega
    · intro j hj1 hj2
      have hjm : j < m := by simpa using hj2
      simp only [diffsOf, List.getElem_zipWith, List.getElem_reverse, List.getElem_drop,
        List.getElem_take, List.getElem_map, List.getElem_range, List.length_drop, hSlen, hm]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      congr 1; congr 1; omega
  rw [hds_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  dsimp only [Function.comp_def]
  have hnd : (List.range m).Nodup := List.nodup_range
  have := List.toFinset_card_of_nodup (hnd.filter (fun j => S.getD (n - 1 - j) 0 - S.getD j 0 == d))
  rw [← this]
  congr 1; ext j
  simp [beq_iff_eq]

private lemma canonList_le_mirror (c0 c1 c2 c3 c4 c5 : ℕ) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let m := n / 2
    let S := canonList c0 c1 c2 c3 c4 c5
    ∀ q < m, S.getD q 0 ≤ S.getD (n - 1 - q) 0 ∧ S.getD (n - 1 - q) 0 ≤ 5 := by
  intro n m S q hqm
  have hn : n = c0 + c1 + c2 + c3 + c4 + c5 := rfl
  have hm : m = n / 2 := rfl
  have hSlen : S.length = n := by simp [S, canonList, hn, Nat.add_assoc]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hsort : S.Pairwise (· ≤ ·) := by
    simp only [S, canonList, List.append_assoc, List.pairwise_append, List.pairwise_replicate,
      List.mem_append, List.mem_replicate]
    refine ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl,
      ⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hle : S[q]'(by omega) ≤ S[n - 1 - q]'(by omega) :=
    List.pairwise_iff_getElem.mp hsort q (n - 1 - q) (by omega) (by omega) (by omega)
  have hlt : S[n - 1 - q]'(by omega) ≤ 5 := by
    have hv : S[n - 1 - q]'(by omega) ∈ canonList c0 c1 c2 c3 c4 c5 := List.getElem_mem _
    simp only [canonList, List.mem_append, List.mem_replicate] at hv
    rcases hv with (((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
  exact ⟨hle, hlt⟩

private lemma diffTupOfList_canonList (c0 c1 c2 c3 c4 c5 : ℕ) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let p := pairCounts c0 c1 c2 c3 c4 c5 (n / 2)
    diffTupOfList (canonList c0 c1 c2 c3 c4 c5) = (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1) := by
  intro n p
  set S := canonList c0 c1 c2 c3 c4 c5
  set m := n / 2
  have hcnt_eq := canonList_diffsOf_count c0 c1 c2 c3 c4 c5
  dsimp only at hcnt_eq
  have hpair := canonList_pair_card c0 c1 c2 c3 c4 c5
  have hle_q := canonList_le_mirror c0 c1 c2 c3 c4 c5
  dsimp only at hle_q
  have hsplit : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ q ∈ Finset.range ((c0 + c1 + c2 + c3 + c4 + c5) / 2), ¬ (P q ∧ Q q)) →
      ((Finset.range ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).filter (fun q => P q ∨ Q q)).card =
      ((Finset.range ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).filter P).card +
      ((Finset.range ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).filter Q).card := by
    intro P Q _ _ hdisj
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    exact fun q hq hP hQ => hdisj q hq ⟨hP, hQ⟩
  unfold diffTupOfList
  simp only [p, pairCounts, n, S]
  simp only [hcnt_eq]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- d = 5: only (0, 5)
    have hp05 := hpair 0 5 (by omega) (by omega); simp only [lowC, highC] at hp05
    rw [← hp05]
    apply congrArg Finset.card; ext q; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqm, heq⟩; have := hle_q q hqm; exact ⟨hqm, by omega, by omega⟩
    · rintro ⟨hqm, h1, h2⟩; exact ⟨hqm, by omega⟩
  · -- d = 4: (0, 4) ∪ (1, 5)
    have hp04 := hpair 0 4 (by omega) (by omega); have hp15 := hpair 1 5 (by omega) (by omega)
    simp only [lowC, highC] at hp04 hp15
    rw [← hp04, ← hp15, ← hsplit]
    · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqm, heq⟩; have := hle_q q hqm; exact ⟨hqm, by omega⟩
      · rintro ⟨hqm, h⟩; exact ⟨hqm, by omega⟩
    · intro q _; omega
  · -- d = 3: (0, 3) ∪ (1, 4) ∪ (2, 5)
    have hp03 := hpair 0 3 (by omega) (by omega); have hp14 := hpair 1 4 (by omega) (by omega)
    have hp25 := hpair 2 5 (by omega) (by omega)
    simp only [lowC, highC] at hp03 hp14 hp25
    rw [← hp03, ← hp14, ← hp25, ← hsplit, ← hsplit]
    · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqm, heq⟩; have := hle_q q hqm; exact ⟨hqm, by omega⟩
      · rintro ⟨hqm, h⟩; exact ⟨hqm, by omega⟩
    · intro q _; omega
    · intro q _; omega
  · -- d = 2: (0, 2) ∪ (1, 3) ∪ (2, 4) ∪ (3, 5)
    have hp02 := hpair 0 2 (by omega) (by omega); have hp13 := hpair 1 3 (by omega) (by omega)
    have hp24 := hpair 2 4 (by omega) (by omega); have hp35 := hpair 3 5 (by omega) (by omega)
    simp only [lowC, highC] at hp02 hp13 hp24 hp35
    rw [← hp02, ← hp13, ← hp24, ← hp35, ← hsplit, ← hsplit, ← hsplit]
    · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqm, heq⟩; have := hle_q q hqm; exact ⟨hqm, by omega⟩
      · rintro ⟨hqm, h⟩; exact ⟨hqm, by omega⟩
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega
  · -- d = 1: (0, 1) ∪ (1, 2) ∪ (2, 3) ∪ (3, 4) ∪ (4, 5)
    have hp01 := hpair 0 1 (by omega) (by omega); have hp12 := hpair 1 2 (by omega) (by omega)
    have hp23 := hpair 2 3 (by omega) (by omega); have hp34 := hpair 3 4 (by omega) (by omega)
    have hp45 := hpair 4 5 (by omega) (by omega)
    simp only [lowC, highC] at hp01 hp12 hp23 hp34 hp45
    rw [← hp01, ← hp12, ← hp23, ← hp34, ← hp45, ← hsplit, ← hsplit, ← hsplit, ← hsplit]
    · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqm, heq⟩; have := hle_q q hqm; exact ⟨hqm, by omega⟩
      · rintro ⟨hqm, h⟩; exact ⟨hqm, by omega⟩
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega

private lemma fastCount_sum {n : ℕ} {t : Tup} (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n) :
    fastCount n t 0 + fastCount n t 1 + fastCount n t 2 +
      fastCount n t 3 + fastCount n t 4 + fastCount n t 5 = n := by
  have h := kapDigits_length hk h2k
  have hlt := kapDigits_lt_six (n := n) (t := t)
  have hall : ∀ (L : List ℕ), (∀ d ∈ L, d < 6) →
      L.count 0 + L.count 1 + L.count 2 + L.count 3 + L.count 4 + L.count 5 = L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons a l ih =>
      have ha : a < 6 := hL a (by simp)
      have hrec := ih (fun d hd => hL d (by simp [hd]))
      simp only [List.count_cons, List.length_cons]
      rcases a with _ | _ | _ | _ | _ | _ | _ <;> simp <;> omega
  have htot := hall (kapDigits n t) hlt
  simp only [kapDigits_count hk h2k, h] at htot
  exact htot

private lemma diffTup_kapVal {n : ℕ} {t : Tup} (hv : validTup n t) :
    diffTup (kapVal n t) = nextT n t := by
  unfold diffTup
  rw [digits_kapVal hv]
  set asc := (kapDigits n t).insertionSort (· ≤ ·)
  have hperm : asc.Perm (kapDigits n t) := List.perm_insertionSort _ _
  have hsort : asc.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlt : ∀ d ∈ asc, d < 6 := fun d hd => kapDigits_lt_six d (hperm.mem_iff.mp hd)
  have hcnt : ∀ d, asc.count d = fastCount n t d := fun d => by
    rw [hperm.count_eq, kapDigits_count hv.1 hv.2.1]
  have hcanon := sorted_eq_canonList hsort hlt
  simp only [hcnt] at hcanon
  rw [hcanon]
  have hsum := fastCount_sum hv.1 hv.2.1
  have hres := diffTupOfList_canonList (fastCount n t 0) (fastCount n t 1) (fastCount n t 2)
    (fastCount n t 3) (fastCount n t 4) (fastCount n t 5)
  dsimp only at hres
  rw [hsum] at hres
  exact hres

private lemma kaprekar_kapVal {n : ℕ} {t : Tup} (hn : 2 ≤ n) (hv : validTup n t)
    (hnext : 1 ≤ tupSum (nextT n t)) :
    kaprekar (kapVal n t) = kapVal n (nextT n t) := by
  have hnd := numDigits_kapVal hv
  have hdt := diffTup_kapVal hv
  rw [kaprekar_eq_kapVal hn hnd (by rw [hdt]; exact hnext), hdt]

/-! ### Section 3: Universal `pairCounts` properties, `HiLo`, and potential `phiHD` -/

private lemma pairCounts_sum (c0 c1 c2 c3 c4 c5 : ℕ) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let p := pairCounts c0 c1 c2 c3 c4 c5 (n / 2)
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2 = n / 2 := by
  intro n p
  set S := canonList c0 c1 c2 c3 c4 c5
  have hSlen : S.length = n := by simp [S, canonList, n, Nat.add_assoc]
  have hdt := diffTupOfList_canonList c0 c1 c2 c3 c4 c5
  dsimp only [n, p] at hdt
  have hsum_pos : p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 = tupSum (diffTupOfList S) := by
    rw [hdt]; rfl
  -- Also prove out0 = (diffsOf S).count 0 directly!
  have h0 : p.2.2.2.2.2 = (diffsOf S).count 0 := by
    set m := n / 2
    have hn : n = c0 + c1 + c2 + c3 + c4 + c5 := rfl
    have hcnt0 := canonList_diffsOf_count c0 c1 c2 c3 c4 c5 0
    have hpair := canonList_pair_card c0 c1 c2 c3 c4 c5
    have hle_q := canonList_le_mirror c0 c1 c2 c3 c4 c5
    have hsplit : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ q ∈ Finset.range m, ¬ (P q ∧ Q q)) →
        ((Finset.range m).filter (fun q => P q ∨ Q q)).card =
        ((Finset.range m).filter P).card + ((Finset.range m).filter Q).card := by
      intro P Q _ _ hdisj
      rw [Finset.filter_or, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]
      exact fun q hq hP hQ => hdisj q hq ⟨hP, hQ⟩
    rw [hcnt0]
    simp only [p, pairCounts]
    have h0' := hpair 0 0 (by omega) (by omega)
    have h1' := hpair 1 1 (by omega) (by omega)
    have h2' := hpair 2 2 (by omega) (by omega)
    have h3' := hpair 3 3 (by omega) (by omega)
    have h4' := hpair 4 4 (by omega) (by omega)
    have h5' := hpair 5 5 (by omega) (by omega)
    simp only [lowC, highC, Nat.sub_zero] at h0' h1' h2' h3' h4' h5'
    rw [← h0', ← h1', ← h2', ← h3', ← h4', ← h5',
      ← hsplit, ← hsplit, ← hsplit, ← hsplit, ← hsplit]
    · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqm, h⟩
        refine ⟨hqm, ?_⟩
        rcases h with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega
      · rintro ⟨hqm, hsub⟩
        have := hle_q q hqm
        exact ⟨hqm, by omega⟩
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega
    · intro q _; omega
  have hcsort : S.Pairwise (· ≤ ·) := by
    simp only [S, canonList, List.append_assoc, List.pairwise_append, List.pairwise_replicate,
      List.mem_append, List.mem_replicate]
    refine ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl, ⟨Or.inr le_rfl,
      ⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro a ha b hb; rcases ha with ⟨_, rfl⟩
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hclt : ∀ d ∈ S, d < 6 := by
    intro d hd
    simp only [S, canonList, List.mem_append, List.mem_replicate] at hd
    rcases hd with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
  have hds := diffsOf_sorted_eq hcsort hclt
  have hlen := congrArg List.length hds
  simp only [diffsOf, List.length_zipWith, List.length_reverse, List.length_drop, List.length_take,
    List.length_append, deltasList_length, List.length_replicate, hSlen] at hlen
  have hcnt0 : (diffsOf S).count 0 = n / 2 - tupSum (diffTupOfList S) := by
    rw [hds, List.count_append, deltasList_count, List.count_replicate, hSlen]
    simp
  rw [hsum_pos, h0, hcnt0]
  have : min (n - (n - n / 2)) (n / 2) = n / 2 := by omega
  omega

private lemma nextT_tupSum_le {n : ℕ} {t : Tup} (hk : 1 ≤ tupSum t) (h2k : 2 * tupSum t ≤ n) :
    2 * tupSum (nextT n t) ≤ n := by
  have hsum := fastCount_sum hk h2k
  have hp := pairCounts_sum (fastCount n t 0) (fastCount n t 1) (fastCount n t 2)
    (fastCount n t 3) (fastCount n t 4) (fastCount n t 5)
  dsimp only at hp
  rw [hsum] at hp
  have : tupSum (nextT n t) ≤ n / 2 := by
    unfold nextT tupSum; dsimp only; omega
  omega

private lemma ovI_diag_eq {a b c d m n : ℕ} (h1 : b + c = n) (h2 : a + d = n)
    (hm : 2 * m ≤ n) :
    ovI a b c d m = m - max a c := by
  unfold ovI; omega

private lemma sum6_eq_max6_of_disj {x0 x1 x2 x3 x4 x5 : ℕ}
    (h01 : x0 = 0 ∨ x1 = 0) (h02 : x0 = 0 ∨ x2 = 0) (h03 : x0 = 0 ∨ x3 = 0)
    (h04 : x0 = 0 ∨ x4 = 0) (h05 : x0 = 0 ∨ x5 = 0) (h12 : x1 = 0 ∨ x2 = 0)
    (h13 : x1 = 0 ∨ x3 = 0) (h14 : x1 = 0 ∨ x4 = 0) (h15 : x1 = 0 ∨ x5 = 0)
    (h23 : x2 = 0 ∨ x3 = 0) (h24 : x2 = 0 ∨ x4 = 0) (h25 : x2 = 0 ∨ x5 = 0)
    (h34 : x3 = 0 ∨ x4 = 0) (h35 : x3 = 0 ∨ x5 = 0) (h45 : x4 = 0 ∨ x5 = 0) :
    x0 + x1 + x2 + x3 + x4 + x5 =
      max x0 (max x1 (max x2 (max x3 (max x4 x5)))) := by
  by_cases h0 : x0 = 0
  · by_cases h1 : x1 = 0
    · by_cases h2 : x2 = 0
      · by_cases h3 : x3 = 0
        · by_cases h4 : x4 = 0
          · simp [h0, h1, h2, h3, h4]
          · have h5 := h45.resolve_left h4; simp [h0, h1, h2, h3, h5]
        · have h4 := h34.resolve_left h3; have h5 := h35.resolve_left h3; simp [h0, h1, h2, h4, h5]
      · have h3 := h23.resolve_left h2; have h4 := h24.resolve_left h2
        have h5 := h25.resolve_left h2; simp [h0, h1, h3, h4, h5]
    · have h2 := h12.resolve_left h1; have h3 := h13.resolve_left h1
      have h4 := h14.resolve_left h1; have h5 := h15.resolve_left h1; simp [h0, h2, h3, h4, h5]
  · have h1 := h01.resolve_left h0; have h2 := h02.resolve_left h0
    have h3 := h03.resolve_left h0; have h4 := h04.resolve_left h0
    have h5 := h05.resolve_left h0; simp [h1, h2, h3, h4, h5]

private lemma pairCounts_out0_eq (c0 c1 c2 c3 c4 c5 : ℕ) :
    let n := c0 + c1 + c2 + c3 + c4 + c5
    let m := n / 2
    let l1 := c0
    let l2 := l1 + c1
    let l3 := l2 + c2
    let l4 := l3 + c3
    let l5 := l4 + c4
    let h1 := c5
    let h2 := h1 + c4
    let h3 := h2 + c3
    let h4 := h3 + c2
    let h5 := h4 + c1
    (pairCounts c0 c1 c2 c3 c4 c5 m).2.2.2.2.2 =
      max (m - max 0 h5) (max (m - max l1 h4) (max (m - max l2 h3)
        (max (m - max l3 h2) (max (m - max l4 h1) (m - max l5 0))))) := by
  intro n m l1 l2 l3 l4 l5 h1 h2 h3 h4 h5
  have hn : n = c0 + c1 + c2 + c3 + c4 + c5 := rfl
  have hm : 2 * m ≤ n := by omega
  unfold pairCounts
  dsimp only
  have hn_rev : c5 + c4 + c3 + c2 + c1 + c0 = n := by omega
  rw [hn_rev]
  have e0 : ovI 0 l1 h5 n m = m - max 0 h5 := ovI_diag_eq (by omega) (by omega) hm
  have e1 : ovI l1 l2 h4 h5 m = m - max l1 h4 := ovI_diag_eq (by omega) (by omega) hm
  have e2 : ovI l2 l3 h3 h4 m = m - max l2 h3 := ovI_diag_eq (by omega) (by omega) hm
  have e3 : ovI l3 l4 h2 h3 m = m - max l3 h2 := ovI_diag_eq (by omega) (by omega) hm
  have e4 : ovI l4 l5 h1 h2 m = m - max l4 h1 := ovI_diag_eq (by omega) (by omega) hm
  have e5 : ovI l5 n 0 h1 m = m - max l5 0 := ovI_diag_eq (by omega) (by omega) hm
  change ovI 0 l1 h5 n m + ovI l1 l2 h4 h5 m + ovI l2 l3 h3 h4 m +
      ovI l3 l4 h2 h3 m + ovI l4 l5 h1 h2 m + ovI l5 n 0 h1 m = _
  rw [e0, e1, e2, e3, e4, e5]
  clear e0 e1 e2 e3 e4 e5 hn_rev
  exact sum6_eq_max6_of_disj
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

private inductive HiLo
  | h11 | h21 | h22 | h31 | h32 | h33 | h41 | h42 | h43 | h44
  | h51 | h52 | h53 | h54 | h55
  deriving DecidableEq

private def HiLo.hi : HiLo → ℕ
  | .h11 => 1
  | .h21 | .h22 => 2
  | .h31 | .h32 | .h33 => 3
  | .h41 | .h42 | .h43 | .h44 => 4
  | .h51 | .h52 | .h53 | .h54 | .h55 => 5

private def HiLo.lo : HiLo → ℕ
  | .h11 | .h21 | .h31 | .h41 | .h51 => 1
  | .h22 | .h32 | .h42 | .h52 => 2
  | .h33 | .h43 | .h53 => 3
  | .h44 | .h54 => 4
  | .h55 => 5

private def hiLoOf (t : Tup) : HiLo :=
  if t.1 > 0 then
    if t.2.2.2.2 > 0 then .h51 else if t.2.2.2.1 > 0 then .h52
    else if t.2.2.1 > 0 then .h53 else if t.2.1 > 0 then .h54 else .h55
  else if t.2.1 > 0 then
    if t.2.2.2.2 > 0 then .h41 else if t.2.2.2.1 > 0 then .h42
    else if t.2.2.1 > 0 then .h43 else .h44
  else if t.2.2.1 > 0 then
    if t.2.2.2.2 > 0 then .h31 else if t.2.2.2.1 > 0 then .h32 else .h33
  else if t.2.2.2.1 > 0 then
    if t.2.2.2.2 > 0 then .h21 else .h22
  else .h11

private lemma hiLoOf_hi_lo {t : Tup} (hk : 1 ≤ tupSum t) :
    (hiLoOf t).hi = hiOf t ∧ (hiLoOf t).lo = loOf t := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  simp only [tupSum] at hk
  by_cases h5 : t5 > 0 <;> by_cases h4 : t4 > 0 <;> by_cases h3 : t3 > 0 <;>
    by_cases h2 : t2 > 0 <;> by_cases h1 : t1 > 0 <;>
    (simp [hiLoOf, hiOf, loOf, HiLo.hi, HiLo.lo, h5, h4, h3, h2, h1]; try omega)

private def countsHL (hl : HiLo) (B C D : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match hl with
  | .h11 => (1, B - 1, C, C, B - 1, D + 1)
  | .h21 => (1, B - 1, C, C - 1, B + 1, D)
  | .h22 => (0, B + 1, C - 1, C - 1, B + 1, D)
  | .h31 => (1, B - 1, C - 1, C + 1, B, D)
  | .h32 => (0, B + 1, C - 2, C + 1, B, D)
  | .h33 => (0, B, C, C, B, D)
  | .h41 => (1, B - 2, C + 1, C, B, D)
  | .h42 => (0, B, C, C, B, D)
  | .h43 => (0, B - 1, C + 2, C - 1, B, D)
  | .h44 => (0, B - 1, C + 1, C + 1, B - 1, D)
  | .h51 => (1, B, C, C, B, D + 1)
  | .h52 => (0, B + 2, C - 1, C, B, D + 1)
  | .h53 => (0, B + 1, C + 1, C - 1, B, D + 1)
  | .h54 => (0, B + 1, C, C + 1, B - 1, D + 1)
  | .h55 => (0, B + 1, C, C, B + 1, D)

private def validHBCD (hl : HiLo) (B C D : ℕ) : Prop :=
  (match hl with
  | .h55 => B = 0 ∧ C = 0
  | .h54 => 1 ≤ B ∧ C = 0
  | .h53 => 1 ≤ C
  | .h52 => 1 ≤ C
  | .h51 => 1 ≤ B
  | .h44 => 1 ≤ B ∧ C = 0
  | .h43 => 1 ≤ B ∧ 1 ≤ C
  | .h42 => 1 ≤ B ∧ 1 ≤ C
  | .h41 => 2 ≤ B
  | .h33 => B = 0 ∧ 1 ≤ C
  | .h32 => B = 0 ∧ 2 ≤ C
  | .h31 => 1 ≤ B ∧ 1 ≤ C
  | .h22 => B = 0 ∧ 1 ≤ C
  | .h21 => 1 ≤ B ∧ 1 ≤ C
  | .h11 => 2 ≤ B ∧ C = 0) ∧
  9 ≤ 2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D

private def validHBCDB (hl : HiLo) (B C D : ℕ) : Bool :=
  (match hl with
  | .h55 => Nat.beq B 0 && Nat.beq C 0
  | .h54 => Nat.ble 1 B && Nat.beq C 0
  | .h53 => Nat.ble 1 C
  | .h52 => Nat.ble 1 C
  | .h51 => Nat.ble 1 B
  | .h44 => Nat.ble 1 B && Nat.beq C 0
  | .h43 => Nat.ble 1 B && Nat.ble 1 C
  | .h42 => Nat.ble 1 B && Nat.ble 1 C
  | .h41 => Nat.ble 2 B
  | .h33 => Nat.beq B 0 && Nat.ble 1 C
  | .h32 => Nat.beq B 0 && Nat.ble 2 C
  | .h31 => Nat.ble 1 B && Nat.ble 1 C
  | .h22 => Nat.beq B 0 && Nat.ble 1 C
  | .h21 => Nat.ble 1 B && Nat.ble 1 C
  | .h11 => Nat.ble 2 B && Nat.beq C 0) &&
  Nat.ble 9 (2 * ((if Nat.beq hl.hi 5 then 1 else 0) + B + C) + D)

private lemma validHBCDB_eq_true (hl : HiLo) (B C D : ℕ) :
    validHBCDB hl B C D = true ↔ validHBCD hl B C D := by
  cases hl <;> simp [validHBCDB, validHBCD, HiLo.hi, Nat.ble_eq, Nat.beq_eq]

private lemma validHBCD_of_tup {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hv : validTup n t) (ht5 : t.1 ≤ 1) :
    validHBCD (hiLoOf t) (t.2.2.2.2 + t.2.1) (t.2.2.2.1 + t.2.2.1) (n - 2 * tupSum t) := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  rcases hv with ⟨hk, h2k, hk1⟩
  simp only [tupSum] at hk h2k hk1 ⊢
  dsimp only at hk1 ht5 ⊢
  by_cases h5 : t5 > 0 <;> by_cases h4 : t4 > 0 <;> by_cases h3 : t3 > 0 <;>
    by_cases h2 : t2 > 0 <;> by_cases h1 : t1 > 0 <;>
    simp [hiLoOf, validHBCD, HiLo.hi, h5, h4, h3, h2, h1] <;> omega

private lemma countsHL_eq_fastCount {n : ℕ} {t : Tup} (hv : validTup n t) (ht5 : t.1 ≤ 1) :
    let B := t.2.2.2.2 + t.2.1
    let C := t.2.2.2.1 + t.2.2.1
    let D := n - 2 * tupSum t
    countsHL (hiLoOf t) B C D =
      (fastCount n t 0, fastCount n t 1, fastCount n t 2,
       fastCount n t 3, fastCount n t 4, fastCount n t 5) := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  rcases hv with ⟨hk, h2k, hk1⟩
  simp only [tupSum] at hk h2k hk1 ⊢
  dsimp only at hk1 ht5 ⊢
  by_cases h5 : t5 > 0 <;> by_cases h4 : t4 > 0 <;> by_cases h3 : t3 > 0 <;>
    by_cases h2 : t2 > 0 <;> by_cases h1 : t1 > 0 <;>
    (simp [hiLoOf, countsHL, fastCount, hiOf, loOf, tupSum, h5, h4, h3, h2, h1]; omega)

private def outCountsHL (hl : HiLo) (B C D : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c := countsHL hl B C D
  let A := if hl.hi = 5 then 1 else 0
  let m := (2 * (A + B + C) + D) / 2
  pairCounts c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m

private def outTupHL (hl : HiLo) (B C D : ℕ) : Tup :=
  let p := outCountsHL hl B C D
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)

private def phiHD (hl : HiLo) (D : ℕ) : ℕ :=
  let t0 := D / 2
  if t0 = 0 then (if D = 0 ∧ hl = .h43 then 2 else 1)
  else t0 + (if hl.hi = 3 then 1 else 0)

private lemma countsHL_sum {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) :
    let c := countsHL hl B C D
    c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2 =
      2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D := by
  cases hl <;> simp [validHBCD, countsHL, HiLo.hi] at hv ⊢ <;> omega

private lemma ovI_eq (a b c d m : ℕ) :
    ovI a b c d m = min (min b d) m - max a c := by
  unfold ovI; omega

private lemma pairCounts_hi3_bounds {c0 c1 c2 c3 c4 c5 m : ℕ} (hm1 : 1 ≤ m)
    (hp5 : (pairCounts c0 c1 c2 c3 c4 c5 m).1 = 0)
    (hp4 : (pairCounts c0 c1 c2 c3 c4 c5 m).2.1 = 0)
    (hp3 : 1 ≤ (pairCounts c0 c1 c2 c3 c4 c5 m).2.2.1) :
    (c0 = 0 ∧ c5 = 0 ∧ 1 ≤ c1 ∧ 1 ≤ c4) ∨
    (c0 = 0 ∧ c1 = 0 ∧ 1 ≤ c2 ∧ 1 ≤ c5) ∨
    (c5 = 0 ∧ c4 = 0 ∧ 1 ≤ c0 ∧ 1 ≤ c3) := by
  unfold pairCounts at hp5 hp4 hp3
  dsimp only at hp5 hp4 hp3
  have h05 : ovI 0 c0 0 c5 m = 0 := hp5
  have h04 : ovI 0 c0 c5 (c5 + c4) m = 0 := by omega
  have h15 : ovI c0 (c0 + c1) 0 c5 m = 0 := by omega
  have h03 : ovI 0 c0 (c5 + c4) (c5 + c4 + c3) m ≤ min c0 c3 := by rw [ovI_eq]; omega
  have h14 : ovI c0 (c0 + c1) c5 (c5 + c4) m ≤ min c1 c4 := by rw [ovI_eq]; omega
  have h25 : ovI (c0 + c1) (c0 + c1 + c2) 0 c5 m ≤ min c2 c5 := by rw [ovI_eq]; omega
  have h3sum : 1 ≤ min c0 c3 + min c1 c4 + min c2 c5 := by omega
  clear hp5 hp4 hp3 h03 h14 h25
  rw [ovI_eq] at h05 h04 h15
  have h05' : c0 = 0 ∨ c5 = 0 := by clear h04 h15 h3sum; omega
  have hbase : (c0 = 0 ∧ c5 = 0) ∨ (c0 = 0 ∧ c1 = 0) ∨ (c5 = 0 ∧ c4 = 0) := by
    rcases h05' with hc0 | hc5
    · have : c5 = 0 ∨ c1 = 0 := by clear h05 h04 h3sum; omega
      rcases this with hc5 | hc1
      · exact Or.inl ⟨hc0, hc5⟩
      · exact Or.inr (Or.inl ⟨hc0, hc1⟩)
    · have : c0 = 0 ∨ c4 = 0 := by clear h05 h15 h3sum; omega
      rcases this with hc0 | hc4
      · exact Or.inl ⟨hc0, hc5⟩
      · exact Or.inr (Or.inr ⟨hc5, hc4⟩)
  clear h05 h04 h15 h05'
  rcases hbase with ⟨hc0, hc5⟩ | ⟨hc0, hc1⟩ | ⟨hc5, hc4⟩
  · left; exact ⟨hc0, hc5, by omega, by omega⟩
  · right; left; exact ⟨hc0, hc1, by omega, by omega⟩
  · right; right; exact ⟨hc5, hc4, by omega, by omega⟩

private lemma pairCounts_no_h43_of_p0_zero {c0 c1 c2 c3 c4 c5 : ℕ}
    (heven : (c0 + c1 + c2 + c3 + c4 + c5) % 2 = 0)
    (h9 : 9 ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hc0 : c0 ≤ 1) (hc5 : c5 ≤ 3)
    (hp0 : (pairCounts c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).2.2.2.2.2 = 0)
    (hp5 : (pairCounts c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).1 = 0)
    (hp2 : (pairCounts c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).2.2.2.1 = 0)
    (hp1 : (pairCounts c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).2.2.2.2.1 = 0) :
    c2 = 0 ∧ c3 = 0 ∧ (c0 = 0 ∨ c5 = 0) := by
  set n := c0 + c1 + c2 + c3 + c4 + c5
  set m := n / 2
  have h2m : 2 * m = n := by omega
  have hm4 : 4 ≤ m := by omega
  have hout0 := pairCounts_out0_eq c0 c1 c2 c3 c4 c5
  dsimp only at hout0
  change (pairCounts c0 c1 c2 c3 c4 c5 m).2.2.2.2.2 = _ at hout0
  rw [hp0] at hout0
  have hout0_le :
      max (m - max 0 (c5 + c4 + c3 + c2 + c1))
        (max (m - max c0 (c5 + c4 + c3 + c2))
          (max (m - max (c0 + c1) (c5 + c4 + c3))
            (max (m - max (c0 + c1 + c2) (c5 + c4))
              (max (m - max (c0 + c1 + c2 + c3) c5)
                (m - max (c0 + c1 + c2 + c3 + c4) 0))))) ≤ 0 := hout0.symm.le
  clear hout0
  simp only [Nat.max_le] at hout0_le
  have hcut : c0 + c1 = m ∨ c0 + c1 + c2 = m ∨ c0 + c1 + c2 + c3 = m := by omega
  clear hout0_le
  unfold pairCounts at hp5 hp2 hp1
  dsimp only at hp5 hp2 hp1
  have h05 : ovI 0 c0 0 c5 m = 0 := hp5
  have h13 : ovI c0 (c0 + c1) (c5 + c4) (c5 + c4 + c3) m = 0 := by omega
  have h24 : ovI (c0 + c1) (c0 + c1 + c2) c5 (c5 + c4) m = 0 := by omega
  have h12 : ovI c0 (c0 + c1) (c5 + c4 + c3) (c5 + c4 + c3 + c2) m = 0 := by omega
  have h23 : ovI (c0 + c1) (c0 + c1 + c2) (c5 + c4) (c5 + c4 + c3) m = 0 := by omega
  have h34 : ovI (c0 + c1 + c2) (c0 + c1 + c2 + c3) c5 (c5 + c4) m = 0 := by omega
  clear hp0 hp5 hp2 hp1
  have hc05 : c0 = 0 ∨ c5 = 0 := by clear h13 h24 h12 h23 h34; rw [ovI_eq] at h05; omega
  clear h05
  have hc23 : c2 = 0 ∧ c3 = 0 := by
    rcases hcut with h2 | h3 | h4
    · have h12' : c2 = 0 := by clear h13 h24 h23 h34; rw [ovI_eq] at h12; omega
      have h13' : c3 = 0 := by clear h12 h24 h23 h34; rw [ovI_eq] at h13; omega
      exact ⟨h12', h13'⟩
    · have h23' : c2 = 0 ∨ c3 = 0 := by clear h13 h24 h12 h34; rw [ovI_eq] at h23; omega
      rcases h23' with h2z | h3z
      · have : c3 = 0 := by clear h24 h12 h23 h34; rw [ovI_eq] at h13; omega
        exact ⟨h2z, this⟩
      · have : c2 = 0 := by clear h13 h12 h23 h34; rw [ovI_eq] at h24; omega
        exact ⟨this, h3z⟩
    · have h34' : c3 = 0 := by clear h13 h24 h12 h23; rw [ovI_eq] at h34; omega
      have h24' : c2 = 0 := by clear h13 h12 h23 h34; rw [ovI_eq] at h24; omega
      exact ⟨h24', h34'⟩
  exact ⟨hc23.1, hc23.2, hc05⟩

private lemma add_one_le_of_max6_le {a b c d e f k : ℕ}
    (ha : a + 1 ≤ k) (hb : b + 1 ≤ k) (hc : c + 1 ≤ k)
    (hd : d + 1 ≤ k) (he : e + 1 ≤ k) (hf : f + 1 ≤ k) :
    max a (max b (max c (max d (max e f)))) + 1 ≤ k := by omega

private lemma max6_le {a b c d e f k : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k)
    (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) :
    max a (max b (max c (max d (max e f)))) ≤ k := by omega

set_option maxHeartbeats 400000 in
private lemma phiHD_le_step {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) :
    let p := outCountsHL hl B C D
    let u : Tup := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
    let Du := 2 * p.2.2.2.2.2 + (D % 2)
    phiHD (hiLoOf u) Du ≤ phiHD hl D := by
  intro p u Du
  have hcsum := countsHL_sum hv
  set A := if hl.hi = 5 then 1 else 0
  set n := 2 * (A + B + C) + D
  set m := n / 2
  have hn9 : 9 ≤ n := hv.2
  have hm4 : 4 ≤ m := by omega
  have hp0 : p.2.2.2.2.2 =
      let c := countsHL hl B C D
      let l1 := c.1; let l2 := l1 + c.2.1; let l3 := l2 + c.2.2.1
      let l4 := l3 + c.2.2.2.1; let l5 := l4 + c.2.2.2.2.1
      let h1 := c.2.2.2.2.2; let h2 := h1 + c.2.2.2.2.1; let h3 := h2 + c.2.2.2.1
      let h4 := h3 + c.2.2.1; let h5 := h4 + c.2.1
      max (m - max 0 h5) (max (m - max l1 h4) (max (m - max l2 h3)
        (max (m - max l3 h2) (max (m - max l4 h1) (m - max l5 0))))) := by
    have h := pairCounts_out0_eq (countsHL hl B C D).1 (countsHL hl B C D).2.1
      (countsHL hl B C D).2.2.1 (countsHL hl B C D).2.2.2.1
      (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
    dsimp only at h
    rw [hcsum] at h
    exact h
  have hDu : Du / 2 = p.2.2.2.2.2 := by omega
  have hhi3 : (hiLoOf u).hi = 3 → p.1 = 0 ∧ p.2.1 = 0 ∧ 1 ≤ p.2.2.1 := by
    intro h3
    unfold hiLoOf at h3
    dsimp only [u] at h3
    split_ifs at h3
    all_goals (try simp only [HiLo.hi] at h3)
    all_goals omega
  have hh43 : hiLoOf u = .h43 → p.1 = 0 ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2.1 = 0 := by
    intro h43
    unfold hiLoOf at h43
    dsimp only [u] at h43
    split_ifs at h43
    all_goals (try simp at h43)
    all_goals omega
  have hhi3_c : (hiLoOf u).hi = 3 →
      let c := countsHL hl B C D
      (c.1 = 0 ∧ c.2.2.2.2.2 = 0 ∧ 1 ≤ c.2.1 ∧ 1 ≤ c.2.2.2.2.1) ∨
      (c.1 = 0 ∧ c.2.1 = 0 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c.2.2.2.2.2) ∨
      (c.2.2.2.2.2 = 0 ∧ c.2.2.2.2.1 = 0 ∧ 1 ≤ c.1 ∧ 1 ≤ c.2.2.2.1) := by
    intro h3
    have ⟨hp5, hp4, hp3⟩ := hhi3 h3
    exact pairCounts_hi3_bounds (by omega) hp5 hp4 hp3
  have h43_c : D ≤ 2 → Du = 0 → hiLoOf u = .h43 →
      let c := countsHL hl B C D
      c.2.2.1 = 0 ∧ c.2.2.2.1 = 0 ∧ (c.1 = 0 ∨ c.2.2.2.2.2 = 0) := by
    intro hD2 hDu0 hu43
    have ⟨hp5, hp2, hp1⟩ := hh43 hu43
    have hp0z : p.2.2.2.2.2 = 0 := by omega
    have heven : n % 2 = 0 := by omega
    have hc0 : (countsHL hl B C D).1 ≤ 1 := by cases hl <;> simp [countsHL]
    have hc5 : (countsHL hl B C D).2.2.2.2.2 ≤ 3 := by cases hl <;> simp [countsHL] <;> omega
    have hres := pairCounts_no_h43_of_p0_zero (c0 := (countsHL hl B C D).1)
      (c1 := (countsHL hl B C D).2.1) (c2 := (countsHL hl B C D).2.2.1)
      (c3 := (countsHL hl B C D).2.2.2.1) (c4 := (countsHL hl B C D).2.2.2.2.1)
      (c5 := (countsHL hl B C D).2.2.2.2.2)
      (by rw [hcsum]; exact heven) (by rw [hcsum]; exact hv.2) hc0 hc5
      (by rw [hcsum]; exact hp0z) (by rw [hcsum]; exact hp5)
      (by rw [hcsum]; exact hp2) (by rw [hcsum]; exact hp1)
    exact hres
  clear hhi3 hh43 hcsum
  have hAeq : (if hl.hi = 5 then 1 else 0) = match hl with
      | .h51 | .h52 | .h53 | .h54 | .h55 => 1 | _ => 0 := by cases hl <;> rfl
  have hphi_rhs : phiHD hl D = match hl with
      | .h43 => if D / 2 = 0 then (if D = 0 then 2 else 1) else D / 2
      | .h31 | .h32 | .h33 => if D / 2 = 0 then 1 else D / 2 + 1
      | _ => if D / 2 = 0 then 1 else D / 2 := by
    cases hl <;> simp [phiHD, HiLo.hi]
  rw [hphi_rhs]
  dsimp only [A, n, m] at hp0 hn9 hm4
  unfold validHBCD at hv
  rw [hAeq] at hp0 hn9 hm4 hv
  clear hphi_rhs hAeq
  cases hl <;> (
    simp only [countsHL] at hp0 hhi3_c h43_c
    dsimp only at hv hp0 hn9 hm4 ⊢
    dsimp only [phiHD]
    rw [hDu]
    by_cases hpz : p.2.2.2.2.2 = 0
    · clear hp0
      simp only [hpz, ↓reduceIte]
      by_cases h43 : Du = 0 ∧ hiLoOf u = .h43
      · by_cases hD4 : 4 ≤ D
        · simp only [h43]
          split_ifs <;> omega
        · have hc := h43_c (by omega) h43.1 h43.2
          omega
      · simp only [h43, ↓reduceIte]
        split_ifs <;> omega
    · simp only [hpz, ↓reduceIte]
      by_cases h3 : (hiLoOf u).hi = 3
      · have hc := hhi3_c h3
        simp only [h3, ↓reduceIte]
        rw [hp0]; clear hp0
        rcases hc with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        all_goals (
          first
          | (exfalso; omega)
          | (split_ifs; all_goals (apply add_one_le_of_max6_le <;> omega)))
      · simp only [h3, ↓reduceIte, add_zero]
        rw [hp0]; clear hp0
        split_ifs
        all_goals (apply max6_le <;> omega))


/-! ### Section 4: Pair-deletion rays, topological rank `rankTag`, and cycle classification for `n >= 9` -/

private lemma ovI_dec_lt {l0 l1 l2 l3 l4 l5 l6 h0 h1 h2 h3 h4 h5 h6 m n : ℕ}
    {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (hab : a < b) (hm : 2 * m ≤ n)
    (hl : l0 ≤ l1 ∧ l1 ≤ l2 ∧ l2 ≤ l3 ∧ l3 ≤ l4 ∧ l4 ≤ l5 ∧ l5 ≤ l6)
    (hh : h0 ≤ h1 ∧ h1 ≤ h2 ∧ h2 ≤ h3 ∧ h3 ≤ h4 ∧ h4 ≤ h5 ∧ h5 ≤ h6)
    (L H : ℕ → ℕ)
    (hL0 : L 0 = l0) (hL1 : L 1 = l1) (hL2 : L 2 = l2) (hL3 : L 3 = l3)
    (hL4 : L 4 = l4) (hL5 : L 5 = l5) (hL6 : L 6 = l6)
    (hH0 : H 0 = h0) (hH1 : H 1 = h1) (hH2 : H 2 = h2) (hH3 : H 3 = h3)
    (hH4 : H 4 = h4) (hH5 : H 5 = h5) (hH6 : H 6 = h6)
    (hsum : ∀ x, x ≤ 6 → L x + H (6 - x) = n)
    (hov : 1 ≤ ovI (L a) (L (a + 1)) (H (5 - b)) (H (6 - b)) m) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      let L' := fun x => if x ≤ a then L x else if x ≤ b then L x - 1 else L x - 2
      let H' := fun x => if x ≤ 5 - b then H x else if x ≤ 5 - a then H x - 1 else H x - 2
      ovI (L' i) (L' (i + 1)) (H' (5 - j)) (H' (6 - j)) (m - 1) =
        ovI (L i) (L (i + 1)) (H (5 - j)) (H (6 - j)) m - (if i = a ∧ j = b then 1 else 0) := by
  intro i j hi hj hij L' H'
  have hLmono : ∀ x y, x ≤ y → y ≤ 6 → L x ≤ L y := by
    intro x y hxy hy
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hL0, hL1, hL2, hL3, hL4, hL5, hL6] at * <;> omega
  have hHmono : ∀ x y, x ≤ y → y ≤ 6 → H x ≤ H y := by
    intro x y hxy hy
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hH0, hH1, hH2, hH3, hH4, hH5, hH6] at * <;> omega
  have hhov : L a < L (a + 1) ∧ L a < H (6 - b) ∧ L a < m ∧
      H (5 - b) < L (a + 1) ∧ H (5 - b) < H (6 - b) ∧ H (5 - b) < m := by
    rw [ovI_eq] at hov; omega
  have hLb1 : m + 1 ≤ L (b + 1) := by
    have hs := hsum (b + 1) (by omega)
    rw [show 6 - (b + 1) = 5 - b by omega] at hs; omega
  have hH6a : m + 1 ≤ H (6 - a) := by
    have hs := hsum a (by omega); omega
  have hLclamp : ∀ x ≤ 6, min (L' x) (m - 1) = min (if x ≤ a then L x else L x - 1) (m - 1) := by
    intro x hx
    dsimp only [L']
    by_cases hxa : x ≤ a
    · simp [hxa]
    · by_cases hxb : x ≤ b
      · simp [hxa, hxb]
      · have := hLmono (b + 1) x (by omega) hx
        simp only [hxa, hxb, ↓reduceIte]; omega
  have hHclamp : ∀ x ≤ 6,
      min (H' x) (m - 1) = min (if x ≤ 5 - b then H x else H x - 1) (m - 1) := by
    intro x hx
    dsimp only [H']
    by_cases hxb : x ≤ 5 - b
    · simp [hxb]
    · by_cases hxa : x ≤ 5 - a
      · simp [hxb, hxa]
      · have := hHmono (6 - a) x (by omega) hx
        simp only [hxb, hxa, ↓reduceIte]; omega
  have h1 : L i ≤ L (i + 1) := hLmono i (i + 1) (by omega) (by omega)
  have h2 : H (5 - j) ≤ H (6 - j) := hHmono (5 - j) (6 - j) (by omega) (by omega)
  have hLia : i < a → L (i + 1) ≤ L a := fun h => hLmono (i + 1) a (by omega) (by omega)
  have hLai : a < i → L (a + 1) ≤ L i := fun h => hLmono (a + 1) i (by omega) (by omega)
  have hHjb : b < j → H (6 - j) ≤ H (5 - b) := fun h => hHmono (6 - j) (5 - b) (by omega) (by omega)
  have hHbj : j < b → H (6 - b) ≤ H (5 - j) := fun h => hHmono (6 - b) (5 - j) (by omega) (by omega)
  have hcl : ovI (L' i) (L' (i + 1)) (H' (5 - j)) (H' (6 - j)) (m - 1) =
      ovI (if i ≤ a then L i else L i - 1) (if i + 1 ≤ a then L (i + 1) else L (i + 1) - 1)
          (if 5 - j ≤ 5 - b then H (5 - j) else H (5 - j) - 1)
          (if 6 - j ≤ 5 - b then H (6 - j) else H (6 - j) - 1) (m - 1) := by
    unfold ovI
    rw [hLclamp i (by omega), hLclamp (i + 1) (by omega),
      hHclamp (5 - j) (by omega), hHclamp (6 - j) (by omega)]
  rw [hcl, ovI_eq, ovI_eq]
  clear hcl hov hL0 hL1 hL2 hL3 hL4 hL5 hL6 hH0 hH1 hH2 hH3 hH4 hH5 hH6 hl hh hsum hLmono hHmono hLclamp hHclamp L' H'
  by_cases hia : i < a
  · have hli := hLia hia
    have c1 : i ≤ a := by omega
    have c2 : i + 1 ≤ a := by omega
    simp only [c1, c2, ↓reduceIte]
    by_cases hjb : b < j
    · have hhj := hHjb hjb
      have c3 : 5 - j ≤ 5 - b := by omega
      have c4 : 6 - j ≤ 5 - b := by omega
      have c5 : ¬ (i = a ∧ j = b) := by omega
      simp only [c3, c4, c5, ↓reduceIte]
      clear hLia hLai hHjb hHbj; omega
    · by_cases heq : j = b
      · subst heq
        have c3 : 5 - j ≤ 5 - j := le_rfl
        have c4 : ¬ (6 - j ≤ 5 - j) := by omega
        have c5 : i ≠ a := by omega
        simp only [c3, c4, c5, false_and, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · have hhj := hHbj (by omega)
        have c3 : ¬ (5 - j ≤ 5 - b) := by omega
        have c4 : ¬ (6 - j ≤ 5 - b) := by omega
        have c5 : ¬ (i = a ∧ j = b) := by omega
        simp only [c3, c4, c5, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
  · by_cases heqi : i = a
    · subst heqi
      have c1 : i ≤ i := le_rfl
      have c2 : ¬ (i + 1 ≤ i) := by omega
      simp only [c1, c2, ↓reduceIte]
      by_cases hjb : b < j
      · have hhj := hHjb hjb
        have c3 : 5 - j ≤ 5 - b := by omega
        have c4 : 6 - j ≤ 5 - b := by omega
        have c5 : j ≠ b := by omega
        simp only [c3, c4, c5, and_false, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · by_cases heqj : j = b
        · subst heqj
          have c3 : 5 - j ≤ 5 - j := le_rfl
          have c4 : ¬ (6 - j ≤ 5 - j) := by omega
          simp only [c3, c4, and_self, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
        · have hhj := hHbj (by omega)
          have c3 : ¬ (5 - j ≤ 5 - b) := by omega
          have c4 : ¬ (6 - j ≤ 5 - b) := by omega
          have c5 : j ≠ b := by omega
          simp only [c3, c4, c5, and_false, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
    · have hli := hLai (by omega)
      have c1 : ¬ (i ≤ a) := by omega
      have c2 : ¬ (i + 1 ≤ a) := by omega
      simp only [c1, c2, ↓reduceIte]
      by_cases hjb : b < j
      · have hhj := hHjb hjb
        have c3 : 5 - j ≤ 5 - b := by omega
        have c4 : 6 - j ≤ 5 - b := by omega
        have c5 : ¬ (i = a ∧ j = b) := by omega
        simp only [c3, c4, c5, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · by_cases heqj : j = b
        · subst heqj
          have c3 : 5 - j ≤ 5 - j := le_rfl
          have c4 : ¬ (6 - j ≤ 5 - j) := by omega
          have c5 : i ≠ a := by omega
          simp only [c3, c4, c5, false_and, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
        · have hhj := hHbj (by omega)
          have c3 : ¬ (5 - j ≤ 5 - b) := by omega
          have c4 : ¬ (6 - j ≤ 5 - b) := by omega
          have c5 : ¬ (i = a ∧ j = b) := by omega
          simp only [c3, c4, c5, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega

private lemma ovI_dec_eq {l0 l1 l2 l3 l4 l5 l6 h0 h1 h2 h3 h4 h5 h6 m n : ℕ}
    {a : ℕ} (ha : a ≤ 5) (hm : 2 * m ≤ n)
    (hl : l0 ≤ l1 ∧ l1 ≤ l2 ∧ l2 ≤ l3 ∧ l3 ≤ l4 ∧ l4 ≤ l5 ∧ l5 ≤ l6)
    (hh : h0 ≤ h1 ∧ h1 ≤ h2 ∧ h2 ≤ h3 ∧ h3 ≤ h4 ∧ h4 ≤ h5 ∧ h5 ≤ h6)
    (L H : ℕ → ℕ)
    (hL0 : L 0 = l0) (hL1 : L 1 = l1) (hL2 : L 2 = l2) (hL3 : L 3 = l3)
    (hL4 : L 4 = l4) (hL5 : L 5 = l5) (hL6 : L 6 = l6)
    (hH0 : H 0 = h0) (hH1 : H 1 = h1) (hH2 : H 2 = h2) (hH3 : H 3 = h3)
    (hH4 : H 4 = h4) (hH5 : H 5 = h5) (hH6 : H 6 = h6)
    (hsum : ∀ x, x ≤ 6 → L x + H (6 - x) = n)
    (hov : 1 ≤ ovI (L a) (L (a + 1)) (H (5 - a)) (H (6 - a)) m) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      let L' := fun x => if x ≤ a then L x else L x - 2
      let H' := fun x => if x ≤ 5 - a then H x else H x - 2
      ovI (L' i) (L' (i + 1)) (H' (5 - j)) (H' (6 - j)) (m - 1) =
        ovI (L i) (L (i + 1)) (H (5 - j)) (H (6 - j)) m - (if i = a ∧ j = a then 1 else 0) := by
  intro i j hi hj hij L' H'
  have hLmono : ∀ x y, x ≤ y → y ≤ 6 → L x ≤ L y := by
    intro x y hxy hy
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hL0, hL1, hL2, hL3, hL4, hL5, hL6] at * <;> omega
  have hHmono : ∀ x y, x ≤ y → y ≤ 6 → H x ≤ H y := by
    intro x y hxy hy
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hH0, hH1, hH2, hH3, hH4, hH5, hH6] at * <;> omega
  have hhov : L a < L (a + 1) ∧ L a < H (6 - a) ∧ L a < m ∧
      H (5 - a) < L (a + 1) ∧ H (5 - a) < H (6 - a) ∧ H (5 - a) < m := by
    rw [ovI_eq] at hov; omega
  have hs1 : L (a + 1) + H (5 - a) = n := by
    have := hsum (a + 1) (by omega); rwa [show 6 - (a + 1) = 5 - a by omega] at this
  have hs2 : L a + H (6 - a) = n := hsum a (by omega)
  have h1 : L i ≤ L (i + 1) := hLmono i (i + 1) (by omega) (by omega)
  have h2 : H (5 - j) ≤ H (6 - j) := hHmono (5 - j) (6 - j) (by omega) (by omega)
  have hLia : i < a → L (i + 1) ≤ L a := fun h => hLmono (i + 1) a (by omega) (by omega)
  have hLai : a < i → L (a + 1) ≤ L i := fun h => hLmono (a + 1) i (by omega) (by omega)
  have hHjb : a < j → H (6 - j) ≤ H (5 - a) := fun h => hHmono (6 - j) (5 - a) (by omega) (by omega)
  have hHbj : j < a → H (6 - a) ≤ H (5 - j) := fun h => hHmono (6 - a) (5 - j) (by omega) (by omega)
  rw [ovI_eq, ovI_eq]
  dsimp only [L', H']
  clear hov hL0 hL1 hL2 hL3 hL4 hL5 hL6 hH0 hH1 hH2 hH3 hH4 hH5 hH6 hl hh hsum hLmono hHmono L' H'
  by_cases hia : i < a
  · have hli := hLia hia
    have c1 : i ≤ a := by omega
    have c2 : i + 1 ≤ a := by omega
    simp only [c1, c2, ↓reduceIte]
    by_cases hjb : a < j
    · have hhj := hHjb hjb
      have c3 : 5 - j ≤ 5 - a := by omega
      have c4 : 6 - j ≤ 5 - a := by omega
      have c5 : ¬ (i = a ∧ j = a) := by omega
      simp only [c3, c4, c5, ↓reduceIte]
      clear hLia hLai hHjb hHbj; omega
    · by_cases heq : j = a
      · subst heq
        have c3 : 5 - j ≤ 5 - j := le_rfl
        have c4 : ¬ (6 - j ≤ 5 - j) := by omega
        have c5 : i ≠ j := by omega
        simp only [c3, c4, c5, false_and, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · have hhj := hHbj (by omega)
        have c3 : ¬ (5 - j ≤ 5 - a) := by omega
        have c4 : ¬ (6 - j ≤ 5 - a) := by omega
        have c5 : ¬ (i = a ∧ j = a) := by omega
        simp only [c3, c4, c5, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
  · by_cases heqi : i = a
    · subst heqi
      have c1 : i ≤ i := le_rfl
      have c2 : ¬ (i + 1 ≤ i) := by omega
      simp only [c1, c2, ↓reduceIte]
      by_cases hjb : i < j
      · have hhj := hHjb hjb
        have c3 : 5 - j ≤ 5 - i := by omega
        have c4 : 6 - j ≤ 5 - i := by omega
        have c5 : j ≠ i := by omega
        simp only [c3, c4, c5, and_false, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · by_cases heqj : j = i
        · subst heqj
          have c3 : 5 - j ≤ 5 - j := le_rfl
          have c4 : ¬ (6 - j ≤ 5 - j) := by omega
          simp only [c3, c4, and_self, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
        · have hhj := hHbj (by omega)
          have c3 : ¬ (5 - j ≤ 5 - i) := by omega
          have c4 : ¬ (6 - j ≤ 5 - i) := by omega
          have c5 : j ≠ i := by omega
          simp only [c3, c4, c5, and_false, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
    · have hli := hLai (by omega)
      have c1 : ¬ (i ≤ a) := by omega
      have c2 : ¬ (i + 1 ≤ a) := by omega
      simp only [c1, c2, ↓reduceIte]
      by_cases hjb : a < j
      · have hhj := hHjb hjb
        have c3 : 5 - j ≤ 5 - a := by omega
        have c4 : 6 - j ≤ 5 - a := by omega
        have c5 : ¬ (i = a ∧ j = a) := by omega
        simp only [c3, c4, c5, ↓reduceIte]
        clear hLia hLai hHjb hHbj; omega
      · by_cases heqj : j = a
        · subst heqj
          have c3 : 5 - j ≤ 5 - j := le_rfl
          have c4 : ¬ (6 - j ≤ 5 - j) := by omega
          have c5 : i ≠ j := by omega
          simp only [c3, c4, c5, false_and, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega
        · have hhj := hHbj (by omega)
          have c3 : ¬ (5 - j ≤ 5 - a) := by omega
          have c4 : ¬ (6 - j ≤ 5 - a) := by omega
          have c5 : ¬ (i = a ∧ j = a) := by omega
          simp only [c3, c4, c5, ↓reduceIte]
          clear hLia hLai hHjb hHbj; omega

private def ovAt (c0 c1 c2 c3 c4 c5 m i j : ℕ) : ℕ :=
  ovI (lowC c0 c1 c2 c3 c4 c5 i) (lowC c0 c1 c2 c3 c4 c5 (i + 1))
    (highC c0 c1 c2 c3 c4 c5 (5 - j)) (highC c0 c1 c2 c3 c4 c5 (6 - j)) m

private lemma pairCounts_eq_ovAt (c0 c1 c2 c3 c4 c5 m : ℕ) :
    pairCounts c0 c1 c2 c3 c4 c5 m =
      (ovAt c0 c1 c2 c3 c4 c5 m 0 5,
       ovAt c0 c1 c2 c3 c4 c5 m 0 4 + ovAt c0 c1 c2 c3 c4 c5 m 1 5,
       ovAt c0 c1 c2 c3 c4 c5 m 0 3 + ovAt c0 c1 c2 c3 c4 c5 m 1 4 + ovAt c0 c1 c2 c3 c4 c5 m 2 5,
       ovAt c0 c1 c2 c3 c4 c5 m 0 2 + ovAt c0 c1 c2 c3 c4 c5 m 1 3 + ovAt c0 c1 c2 c3 c4 c5 m 2 4 +
         ovAt c0 c1 c2 c3 c4 c5 m 3 5,
       ovAt c0 c1 c2 c3 c4 c5 m 0 1 + ovAt c0 c1 c2 c3 c4 c5 m 1 2 + ovAt c0 c1 c2 c3 c4 c5 m 2 3 +
         ovAt c0 c1 c2 c3 c4 c5 m 3 4 + ovAt c0 c1 c2 c3 c4 c5 m 4 5,
       ovAt c0 c1 c2 c3 c4 c5 m 0 0 + ovAt c0 c1 c2 c3 c4 c5 m 1 1 + ovAt c0 c1 c2 c3 c4 c5 m 2 2 +
         ovAt c0 c1 c2 c3 c4 c5 m 3 3 + ovAt c0 c1 c2 c3 c4 c5 m 4 4 + ovAt c0 c1 c2 c3 c4 c5 m 5 5) := by
  rfl

private lemma lowC_add_highC (c0 c1 c2 c3 c4 c5 : ℕ) :
    ∀ x ≤ 6, lowC c0 c1 c2 c3 c4 c5 x + highC c0 c1 c2 c3 c4 c5 (6 - x) =
      c0 + c1 + c2 + c3 + c4 + c5 := by
  intro x hx
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC, highC] <;> omega

private lemma ovAt_dec_14 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc1 : 1 ≤ c1) (hc4 : 1 ≤ c4)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 4) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 (c1 - 1) c2 c3 (c4 - 1) c5 (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 1 ∧ j = 4 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_lt (a := 1) (b := 4) (by omega) (by omega) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 (c1 - 1) c2 c3 (c4 - 1) c5 x =
      if x ≤ 1 then lowC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 4 then lowC c0 c1 c2 c3 c4 c5 x - 1 else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 (c1 - 1) c2 c3 (c4 - 1) c5 x =
      if x ≤ 1 then highC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 4 then highC c0 c1 c2 c3 c4 c5 x - 1 else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_23 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 3) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 (c2 - 1) (c3 - 1) c4 c5 (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 2 ∧ j = 3 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_lt (a := 2) (b := 3) (by omega) (by omega) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 (c2 - 1) (c3 - 1) c4 c5 x =
      if x ≤ 2 then lowC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 3 then lowC c0 c1 c2 c3 c4 c5 x - 1 else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 (c2 - 1) (c3 - 1) c4 c5 x =
      if x ≤ 2 then highC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 3 then highC c0 c1 c2 c3 c4 c5 x - 1 else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_15 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc1 : 1 ≤ c1) (hc5 : 1 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 5) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 (c1 - 1) c2 c3 c4 (c5 - 1) (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 1 ∧ j = 5 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_lt (a := 1) (b := 5) (by omega) (by omega) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 (c1 - 1) c2 c3 c4 (c5 - 1) x =
      if x ≤ 1 then lowC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 5 then lowC c0 c1 c2 c3 c4 c5 x - 1 else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 (c1 - 1) c2 c3 c4 (c5 - 1) x =
      if x ≤ 0 then highC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 4 then highC c0 c1 c2 c3 c4 c5 x - 1 else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_25 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc2 : 1 ≤ c2) (hc5 : 1 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 5) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 (c2 - 1) c3 c4 (c5 - 1) (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 2 ∧ j = 5 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_lt (a := 2) (b := 5) (by omega) (by omega) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 (c2 - 1) c3 c4 (c5 - 1) x =
      if x ≤ 2 then lowC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 5 then lowC c0 c1 c2 c3 c4 c5 x - 1 else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 (c2 - 1) c3 c4 (c5 - 1) x =
      if x ≤ 0 then highC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 3 then highC c0 c1 c2 c3 c4 c5 x - 1 else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_24 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc2 : 1 ≤ c2) (hc4 : 1 ≤ c4)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 4) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 (c2 - 1) c3 (c4 - 1) c5 (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 2 ∧ j = 4 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_lt (a := 2) (b := 4) (by omega) (by omega) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 (c2 - 1) c3 (c4 - 1) c5 x =
      if x ≤ 2 then lowC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 4 then lowC c0 c1 c2 c3 c4 c5 x - 1 else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 (c2 - 1) c3 (c4 - 1) c5 x =
      if x ≤ 1 then highC c0 c1 c2 c3 c4 c5 x
      else if x ≤ 3 then highC c0 c1 c2 c3 c4 c5 x - 1 else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_55 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 5 5) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 c2 c3 c4 (c5 - 2) (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 5 ∧ j = 5 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_eq (a := 5) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 c2 c3 c4 (c5 - 2) x =
      if x ≤ 5 then lowC c0 c1 c2 c3 c4 c5 x else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 c2 c3 c4 (c5 - 2) x =
      if x ≤ 0 then highC c0 c1 c2 c3 c4 c5 x else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_44 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc4 : 2 ≤ c4)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 4 4) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 c2 c3 (c4 - 2) c5 (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 4 ∧ j = 4 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_eq (a := 4) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 c2 c3 (c4 - 2) c5 x =
      if x ≤ 4 then lowC c0 c1 c2 c3 c4 c5 x else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 c2 c3 (c4 - 2) c5 x =
      if x ≤ 1 then highC c0 c1 c2 c3 c4 c5 x else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

private lemma ovAt_dec_33 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc3 : 2 ≤ c3)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 3 3) :
    ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 c2 (c3 - 2) c4 c5 (m - 1) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j - (if i = 3 ∧ j = 3 then 1 else 0) := by
  intro i j hi hj hij
  have h := ovI_dec_eq (a := 3) (by omega) hm
    (l0 := 0) (l1 := c0) (l2 := c0+c1) (l3 := c0+c1+c2) (l4 := c0+c1+c2+c3)
    (l5 := c0+c1+c2+c3+c4) (l6 := c0+c1+c2+c3+c4+c5)
    (h0 := 0) (h1 := c5) (h2 := c5+c4) (h3 := c5+c4+c3) (h4 := c5+c4+c3+c2)
    (h5 := c5+c4+c3+c2+c1) (h6 := c5+c4+c3+c2+c1+c0)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (lowC c0 c1 c2 c3 c4 c5) (highC c0 c1 c2 c3 c4 c5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (lowC_add_highC c0 c1 c2 c3 c4 c5) hov i j hi hj hij
  have hL : ∀ x ≤ 6, lowC c0 c1 c2 (c3 - 2) c4 c5 x =
      if x ≤ 3 then lowC c0 c1 c2 c3 c4 c5 x else lowC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowC] <;> omega
  have hH : ∀ x ≤ 6, highC c0 c1 c2 (c3 - 2) c4 c5 x =
      if x ≤ 2 then highC c0 c1 c2 c3 c4 c5 x else highC c0 c1 c2 c3 c4 c5 x - 2 := by
    intro x hx; rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [highC] <;> omega
  unfold ovAt
  rw [hL i (by omega), hL (i + 1) (by omega), hH (5 - j) (by omega), hH (6 - j) (by omega)]
  exact h

-- Helper: lift any pointwise `ovAt` equation to `pairCounts`!
private lemma pairCounts_dec_14 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc1 : 1 ≤ c1) (hc4 : 1 ≤ c4)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5) (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 4) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 (c1 - 1) c2 c3 (c4 - 1) c5 (m - 1) =
      (p.1, p.2.1, p.2.2.1 - 1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2) := by
  have h := ovAt_dec_14 hc1 hc4 hm hov
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [h 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 4 (by omega) (by omega) (by omega), h 1 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 3 (by omega) (by omega) (by omega), h 1 4 (by omega) (by omega) (by omega),
      h 2 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [h 0 2 (by omega) (by omega) (by omega), h 1 3 (by omega) (by omega) (by omega),
      h 2 4 (by omega) (by omega) (by omega), h 3 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 1 (by omega) (by omega) (by omega), h 1 2 (by omega) (by omega) (by omega),
      h 2 3 (by omega) (by omega) (by omega), h 3 4 (by omega) (by omega) (by omega),
      h 4 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 0 (by omega) (by omega) (by omega), h 1 1 (by omega) (by omega) (by omega),
      h 2 2 (by omega) (by omega) (by omega), h 3 3 (by omega) (by omega) (by omega),
      h 4 4 (by omega) (by omega) (by omega), h 5 5 (by omega) (by omega) (by omega)]; simp

private lemma pairCounts_dec_23 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc2 : 1 ≤ c2) (hc3 : 1 ≤ c3)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5) (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 3) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 c1 (c2 - 1) (c3 - 1) c4 c5 (m - 1) =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1 - 1, p.2.2.2.2.2) := by
  have h := ovAt_dec_23 hc2 hc3 hm hov
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [h 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 4 (by omega) (by omega) (by omega), h 1 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 3 (by omega) (by omega) (by omega), h 1 4 (by omega) (by omega) (by omega),
      h 2 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 2 (by omega) (by omega) (by omega), h 1 3 (by omega) (by omega) (by omega),
      h 2 4 (by omega) (by omega) (by omega), h 3 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 1 (by omega) (by omega) (by omega), h 1 2 (by omega) (by omega) (by omega),
      h 2 3 (by omega) (by omega) (by omega), h 3 4 (by omega) (by omega) (by omega),
      h 4 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [h 0 0 (by omega) (by omega) (by omega), h 1 1 (by omega) (by omega) (by omega),
      h 2 2 (by omega) (by omega) (by omega), h 3 3 (by omega) (by omega) (by omega),
      h 4 4 (by omega) (by omega) (by omega), h 5 5 (by omega) (by omega) (by omega)]; simp

private lemma pairCounts_dec_55 {c0 c1 c2 c3 c4 c5 m : ℕ} (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5) (hov : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 5 5) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 c1 c2 c3 c4 (c5 - 2) (m - 1) =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have h := ovAt_dec_55 hc5 hm hov
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [h 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 4 (by omega) (by omega) (by omega), h 1 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 3 (by omega) (by omega) (by omega), h 1 4 (by omega) (by omega) (by omega),
      h 2 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 2 (by omega) (by omega) (by omega), h 1 3 (by omega) (by omega) (by omega),
      h 2 4 (by omega) (by omega) (by omega), h 3 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 1 (by omega) (by omega) (by omega), h 1 2 (by omega) (by omega) (by omega),
      h 2 3 (by omega) (by omega) (by omega), h 3 4 (by omega) (by omega) (by omega),
      h 4 5 (by omega) (by omega) (by omega)]; simp
  · rw [h 0 0 (by omega) (by omega) (by omega), h 1 1 (by omega) (by omega) (by omega),
      h 2 2 (by omega) (by omega) (by omega), h 3 3 (by omega) (by omega) (by omega),
      h 4 4 (by omega) (by omega) (by omega), h 5 5 (by omega) (by omega) (by omega)]; simp; omega

private lemma pairCounts_dec_202 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (hc1 : 2 ≤ c1) (hc4 : 2 ≤ c4) (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov15 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 5) (hov44 : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 4 4) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 (c1 - 2) c2 c3 (c4 - 2) (c5 - 2) (m - 3) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have s1 := ovAt_dec_15 (by omega) (by omega) hm (by omega)
  have h15_1 : 1 ≤ ovAt c0 (c1 - 1) c2 c3 c4 (c5 - 1) (m - 1) 1 5 := by
    rw [s1 1 5 (by omega) (by omega) (by omega)]; simp; omega
  have hm1 : 2 * (m - 1) ≤ c0 + (c1 - 1) + c2 + c3 + c4 + (c5 - 1) := by omega
  have s2 := ovAt_dec_15 (by omega) (by omega) hm1 h15_1
  have h44_2 : 1 ≤ ovAt c0 (c1 - 1 - 1) c2 c3 c4 (c5 - 1 - 1) (m - 1 - 1) 4 4 := by
    rw [s2 4 4 (by omega) (by omega) (by omega), s1 4 4 (by omega) (by omega) (by omega)]; simp; omega
  have hm2 : 2 * (m - 1 - 1) ≤ c0 + (c1 - 1 - 1) + c2 + c3 + c4 + (c5 - 1 - 1) := by omega
  have s3 := ovAt_dec_44 hc4 hm2 h44_2
  have hcomb : ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 (c1 - 2) c2 c3 (c4 - 2) (c5 - 2) (m - 3) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j -
          (if i = 1 ∧ j = 5 then 2 else 0) - (if i = 4 ∧ j = 4 then 1 else 0) := by
    intro i j hi hj hij
    have e1 : c1 - 2 = c1 - 1 - 1 := by omega
    have e5 : c5 - 2 = c5 - 1 - 1 := by omega
    have em : m - 3 = m - 1 - 1 - 1 := by omega
    rw [e1, e5, em, s3 i j hi hj hij, s2 i j hi hj hij, s1 i j hi hj hij]
    split_ifs <;> omega
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [hcomb 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 4 (by omega) (by omega) (by omega), hcomb 1 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [hcomb 0 3 (by omega) (by omega) (by omega), hcomb 1 4 (by omega) (by omega) (by omega),
      hcomb 2 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 2 (by omega) (by omega) (by omega), hcomb 1 3 (by omega) (by omega) (by omega),
      hcomb 2 4 (by omega) (by omega) (by omega), hcomb 3 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 1 (by omega) (by omega) (by omega), hcomb 1 2 (by omega) (by omega) (by omega),
      hcomb 2 3 (by omega) (by omega) (by omega), hcomb 3 4 (by omega) (by omega) (by omega),
      hcomb 4 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 0 (by omega) (by omega) (by omega), hcomb 1 1 (by omega) (by omega) (by omega),
      hcomb 2 2 (by omega) (by omega) (by omega), hcomb 3 3 (by omega) (by omega) (by omega),
      hcomb 4 4 (by omega) (by omega) (by omega), hcomb 5 5 (by omega) (by omega) (by omega)]; simp; omega

private lemma pairCounts_dec_022 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (hc2 : 2 ≤ c2) (hc3 : 2 ≤ c3) (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov25 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 5) (hov33 : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 3 3) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 c1 (c2 - 2) (c3 - 2) c4 (c5 - 2) (m - 3) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have s1 := ovAt_dec_25 (by omega) (by omega) hm (by omega)
  have h25_1 : 1 ≤ ovAt c0 c1 (c2 - 1) c3 c4 (c5 - 1) (m - 1) 2 5 := by
    rw [s1 2 5 (by omega) (by omega) (by omega)]; simp; omega
  have hm1 : 2 * (m - 1) ≤ c0 + c1 + (c2 - 1) + c3 + c4 + (c5 - 1) := by omega
  have s2 := ovAt_dec_25 (by omega) (by omega) hm1 h25_1
  have h33_2 : 1 ≤ ovAt c0 c1 (c2 - 1 - 1) c3 c4 (c5 - 1 - 1) (m - 1 - 1) 3 3 := by
    rw [s2 3 3 (by omega) (by omega) (by omega), s1 3 3 (by omega) (by omega) (by omega)]; simp; omega
  have hm2 : 2 * (m - 1 - 1) ≤ c0 + c1 + (c2 - 1 - 1) + c3 + c4 + (c5 - 1 - 1) := by omega
  have s3 := ovAt_dec_33 hc3 hm2 h33_2
  have hcomb : ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 c1 (c2 - 2) (c3 - 2) c4 (c5 - 2) (m - 3) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j -
          (if i = 2 ∧ j = 5 then 2 else 0) - (if i = 3 ∧ j = 3 then 1 else 0) := by
    intro i j hi hj hij
    have e2 : c2 - 2 = c2 - 1 - 1 := by omega
    have e5 : c5 - 2 = c5 - 1 - 1 := by omega
    have em : m - 3 = m - 1 - 1 - 1 := by omega
    rw [e2, e5, em, s3 i j hi hj hij, s2 i j hi hj hij, s1 i j hi hj hij]
    split_ifs <;> omega
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [hcomb 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 4 (by omega) (by omega) (by omega), hcomb 1 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 3 (by omega) (by omega) (by omega), hcomb 1 4 (by omega) (by omega) (by omega),
      hcomb 2 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [hcomb 0 2 (by omega) (by omega) (by omega), hcomb 1 3 (by omega) (by omega) (by omega),
      hcomb 2 4 (by omega) (by omega) (by omega), hcomb 3 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 1 (by omega) (by omega) (by omega), hcomb 1 2 (by omega) (by omega) (by omega),
      hcomb 2 3 (by omega) (by omega) (by omega), hcomb 3 4 (by omega) (by omega) (by omega),
      hcomb 4 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 0 (by omega) (by omega) (by omega), hcomb 1 1 (by omega) (by omega) (by omega),
      hcomb 2 2 (by omega) (by omega) (by omega), hcomb 3 3 (by omega) (by omega) (by omega),
      hcomb 4 4 (by omega) (by omega) (by omega), hcomb 5 5 (by omega) (by omega) (by omega)]; simp; omega

private lemma pairCounts_dec_222 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (hc1 : 2 ≤ c1) (hc2 : 2 ≤ c2) (hc3 : 2 ≤ c3) (hc4 : 2 ≤ c4) (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov15 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 5)
    (hov24 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 4)
    (hov33 : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 3 3) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 (c1 - 2) (c2 - 2) (c3 - 2) (c4 - 2) (c5 - 2) (m - 5) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1 - 2, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have s1 := ovAt_dec_15 (by omega) (by omega) hm (by omega)
  have s2 := ovAt_dec_15 (c0 := c0) (c1 := c1 - 1) (c2 := c2) (c3 := c3) (c4 := c4)
    (c5 := c5 - 1) (m := m - 1) (by omega) (by omega) (by omega)
    (by rw [s1 1 5 (by omega) (by omega) (by omega)]; simp; omega)
  have s3 := ovAt_dec_24 (c0 := c0) (c1 := c1 - 1 - 1) (c2 := c2) (c3 := c3) (c4 := c4)
    (c5 := c5 - 1 - 1) (m := m - 1 - 1)
    (by omega) (by omega) (by omega)
    (by rw [s2 2 4 (by omega) (by omega) (by omega), s1 2 4 (by omega) (by omega) (by omega)]; simp; omega)
  have s4 := ovAt_dec_24 (c0 := c0) (c1 := c1 - 1 - 1) (c2 := c2 - 1) (c3 := c3) (c4 := c4 - 1)
    (c5 := c5 - 1 - 1) (m := m - 1 - 1 - 1) (by omega) (by omega) (by omega)
    (by rw [s3 2 4 (by omega) (by omega) (by omega), s2 2 4 (by omega) (by omega) (by omega),
        s1 2 4 (by omega) (by omega) (by omega)]; simp; omega)
  have s5 := ovAt_dec_33 (c0 := c0) (c1 := c1 - 1 - 1) (c2 := c2 - 1 - 1) (c3 := c3) (c4 := c4 - 1 - 1)
    (c5 := c5 - 1 - 1) (m := m - 1 - 1 - 1 - 1) hc3 (by omega)
    (by rw [s4 3 3 (by omega) (by omega) (by omega), s3 3 3 (by omega) (by omega) (by omega),
        s2 3 3 (by omega) (by omega) (by omega), s1 3 3 (by omega) (by omega) (by omega)]; simp; omega)
  have hcomb : ∀ i j, i ≤ 5 → j ≤ 5 → i ≤ j →
      ovAt c0 (c1 - 2) (c2 - 2) (c3 - 2) (c4 - 2) (c5 - 2) (m - 5) i j =
        ovAt c0 c1 c2 c3 c4 c5 m i j -
          (if i = 1 ∧ j = 5 then 2 else 0) -
          (if i = 2 ∧ j = 4 then 2 else 0) -
          (if i = 3 ∧ j = 3 then 1 else 0) := by
    intro i j hi hj hij
    have e1 : c1 - 2 = c1 - 1 - 1 := by omega
    have e2 : c2 - 2 = c2 - 1 - 1 := by omega
    have e4 : c4 - 2 = c4 - 1 - 1 := by omega
    have e5 : c5 - 2 = c5 - 1 - 1 := by omega
    have em : m - 5 = m - 1 - 1 - 1 - 1 - 1 := by omega
    rw [e1, e2, e4, e5, em, s5 i j hi hj hij, s4 i j hi hj hij, s3 i j hi hj hij,
      s2 i j hi hj hij, s1 i j hi hj hij]
    split_ifs <;> omega
  simp only [pairCounts_eq_ovAt]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [hcomb 0 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 4 (by omega) (by omega) (by omega), hcomb 1 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [hcomb 0 3 (by omega) (by omega) (by omega), hcomb 1 4 (by omega) (by omega) (by omega),
      hcomb 2 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 2 (by omega) (by omega) (by omega), hcomb 1 3 (by omega) (by omega) (by omega),
      hcomb 2 4 (by omega) (by omega) (by omega), hcomb 3 5 (by omega) (by omega) (by omega)]; simp; omega
  · rw [hcomb 0 1 (by omega) (by omega) (by omega), hcomb 1 2 (by omega) (by omega) (by omega),
      hcomb 2 3 (by omega) (by omega) (by omega), hcomb 3 4 (by omega) (by omega) (by omega),
      hcomb 4 5 (by omega) (by omega) (by omega)]; simp
  · rw [hcomb 0 0 (by omega) (by omega) (by omega), hcomb 1 1 (by omega) (by omega) (by omega),
      hcomb 2 2 (by omega) (by omega) (by omega), hcomb 3 3 (by omega) (by omega) (by omega),
      hcomb 4 4 (by omega) (by omega) (by omega), hcomb 5 5 (by omega) (by omega) (by omega)]; simp; omega

private lemma pairCounts_dec_402 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (hc1 : 4 ≤ c1) (hc4 : 4 ≤ c4) (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov14 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 4)
    (hov15 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 1 5)
    (hov44 : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 4 4) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 (c1 - 4) c2 c3 (c4 - 4) (c5 - 2) (m - 5) =
      (p.1, p.2.1 - 2, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have s1 := ovAt_dec_14 (by omega) (by omega) hm (by omega)
  have s2 := ovAt_dec_14 (c0 := c0) (c1 := c1 - 1) (c2 := c2) (c3 := c3) (c4 := c4 - 1)
    (c5 := c5) (m := m - 1)
    (by omega) (by omega) (by omega)
    (by rw [s1 1 4 (by omega) (by omega) (by omega)]; simp; omega)
  have h15_2 : 2 ≤ ovAt c0 (c1 - 1 - 1) c2 c3 (c4 - 1 - 1) c5 (m - 1 - 1) 1 5 := by
    rw [s2 1 5 (by omega) (by omega) (by omega), s1 1 5 (by omega) (by omega) (by omega)]; simp; omega
  have h44_2 : 1 ≤ ovAt c0 (c1 - 1 - 1) c2 c3 (c4 - 1 - 1) c5 (m - 1 - 1) 4 4 := by
    rw [s2 4 4 (by omega) (by omega) (by omega), s1 4 4 (by omega) (by omega) (by omega)]; simp; omega
  have h202 := pairCounts_dec_202 (c0 := c0) (c1 := c1 - 1 - 1) (c2 := c2) (c3 := c3)
    (c4 := c4 - 1 - 1) (c5 := c5) (m := m - 1 - 1)
    (by omega) (by omega) hc5 (by omega) h15_2 h44_2
  have p1 := pairCounts_dec_14 (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
    (m := m) (by omega) (by omega) hm (by omega)
  have p2 := pairCounts_dec_14 (c0 := c0) (c1 := c1 - 1) (c2 := c2) (c3 := c3) (c4 := c4 - 1)
    (c5 := c5) (m := m - 1) (by omega) (by omega) (by omega)
    (by rw [s1 1 4 (by omega) (by omega) (by omega)]; simp; omega)
  have e1 : c1 - 4 = c1 - 1 - 1 - 2 := by omega
  have e4 : c4 - 4 = c4 - 1 - 1 - 2 := by omega
  have em : m - 5 = m - 1 - 1 - 3 := by omega
  rw [e1, e4, em, h202, p2, p1]
  simp only [show ∀ x, x - 1 - 1 = x - 2 from fun x => by omega]

private lemma pairCounts_dec_042 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (hc2 : 4 ≤ c2) (hc3 : 4 ≤ c3) (hc5 : 2 ≤ c5)
    (hm : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5)
    (hov23 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 3)
    (hov25 : 2 ≤ ovAt c0 c1 c2 c3 c4 c5 m 2 5)
    (hov33 : 1 ≤ ovAt c0 c1 c2 c3 c4 c5 m 3 3) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    pairCounts c0 c1 (c2 - 4) (c3 - 4) c4 (c5 - 2) (m - 5) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1 - 2, p.2.2.2.2.2 - 1) := by
  have s1 := ovAt_dec_23 (by omega) (by omega) hm (by omega)
  have s2 := ovAt_dec_23 (c0 := c0) (c1 := c1) (c2 := c2 - 1) (c3 := c3 - 1) (c4 := c4)
    (c5 := c5) (m := m - 1)
    (by omega) (by omega) (by omega)
    (by rw [s1 2 3 (by omega) (by omega) (by omega)]; simp; omega)
  have h25_2 : 2 ≤ ovAt c0 c1 (c2 - 1 - 1) (c3 - 1 - 1) c4 c5 (m - 1 - 1) 2 5 := by
    rw [s2 2 5 (by omega) (by omega) (by omega), s1 2 5 (by omega) (by omega) (by omega)]; simp; omega
  have h33_2 : 1 ≤ ovAt c0 c1 (c2 - 1 - 1) (c3 - 1 - 1) c4 c5 (m - 1 - 1) 3 3 := by
    rw [s2 3 3 (by omega) (by omega) (by omega), s1 3 3 (by omega) (by omega) (by omega)]; simp; omega
  have h022 := pairCounts_dec_022 (c0 := c0) (c1 := c1) (c2 := c2 - 1 - 1) (c3 := c3 - 1 - 1)
    (c4 := c4) (c5 := c5) (m := m - 1 - 1)
    (by omega) (by omega) hc5 (by omega) h25_2 h33_2
  have p1 := pairCounts_dec_23 (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
    (m := m) (by omega) (by omega) hm (by omega)
  have p2 := pairCounts_dec_23 (c0 := c0) (c1 := c1) (c2 := c2 - 1) (c3 := c3 - 1) (c4 := c4)
    (c5 := c5) (m := m - 1) (by omega) (by omega) (by omega)
    (by rw [s1 2 3 (by omega) (by omega) (by omega)]; simp; omega)
  have e2 : c2 - 4 = c2 - 1 - 1 - 2 := by omega
  have e3 : c3 - 4 = c3 - 1 - 1 - 2 := by omega
  have em : m - 5 = m - 1 - 1 - 3 := by omega
  rw [e2, e3, em, h022, p2, p1]
  simp only [show ∀ x, x - 1 - 1 = x - 2 from fun x => by omega]

private def inCore (hl : HiLo) (B C D : ℕ) : Prop :=
  (hl = .h51 ∧ D < B ∧ D < C) ∨
  (hl = .h41 ∧ D = 0 ∧ 1 ≤ C) ∨
  (hl = .h42 ∧ C = D ∧ 1 ≤ B ∧ B ≤ D) ∨
  (hl = .h33 ∧ C = D) ∨
  (hl = .h41 ∧ D = 1 ∧ C = 0 ∧ 4 ≤ B) ∨
  (hl = .h52 ∧ D = 1 ∧ B = 0 ∧ 3 ≤ C)

private def inCoreB (hl : HiLo) (B C D : ℕ) : Bool :=
  (hl == .h51 && Nat.blt D B && Nat.blt D C) ||
  (hl == .h41 && Nat.beq D 0 && Nat.ble 1 C) ||
  (hl == .h42 && Nat.beq C D && Nat.ble 1 B && Nat.ble B D) ||
  (hl == .h33 && Nat.beq C D) ||
  (hl == .h41 && Nat.beq D 1 && Nat.beq C 0 && Nat.ble 4 B) ||
  (hl == .h52 && Nat.beq D 1 && Nat.beq B 0 && Nat.ble 3 C)

private lemma inCoreB_eq_true (hl : HiLo) (B C D : ℕ) :
    inCoreB hl B C D = true ↔ inCore hl B C D := by
  simp [inCoreB, inCore, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, or_assoc, and_assoc]

private def sgnN (x y : ℕ) : ℕ :=
  if x < y then 0 else if x = y then 1 else 2

private abbrev Tag := HiLo × ℕ × Bool × ℕ × ℕ × ℕ × Bool

private def tagFn (hl : HiLo) (B C D : ℕ) : Tag :=
  (hl, min D 2, decide (B ≤ 1), min C 2, sgnN B D, sgnN C D, decide (C + 3 ≤ D))

private def rankTag : Tag → ℕ
  | (.h11, 0, false, 0, 2, 1, false) => 9
  | (.h11, 1, false, 0, 2, 0, false) => 2
  | (.h11, 2, false, 0, 1, 0, true) => 3
  | (.h11, 2, false, 0, 2, 0, false) => 16
  | (.h11, 2, false, 0, 2, 0, true) => 16
  | (.h21, 0, false, 1, 2, 2, false) => 17
  | (.h21, 1, false, 2, 2, 2, false) => 4
  | (.h21, 1, true, 2, 1, 2, false) => 4
  | (.h21, 2, false, 1, 0, 0, false) => 7
  | (.h21, 2, false, 1, 0, 0, true) => 1
  | (.h21, 2, false, 1, 1, 0, false) => 1
  | (.h21, 2, false, 1, 1, 0, true) => 1
  | (.h21, 2, false, 1, 2, 0, false) => 7
  | (.h21, 2, false, 1, 2, 0, true) => 7
  | (.h21, 2, false, 2, 0, 2, false) => 12
  | (.h21, 2, false, 2, 1, 2, false) => 10
  | (.h21, 2, false, 2, 2, 2, false) => 10
  | (.h21, 2, true, 2, 0, 0, false) => 4
  | (.h21, 2, true, 2, 0, 1, false) => 4
  | (.h21, 2, true, 2, 0, 2, false) => 12
  | (.h22, 0, true, 2, 1, 2, false) => 16
  | (.h22, 1, true, 2, 0, 2, false) => 1
  | (.h22, 2, true, 2, 0, 1, false) => 5
  | (.h22, 2, true, 2, 0, 2, false) => 7
  | (.h31, 0, false, 1, 2, 2, false) => 15
  | (.h31, 0, false, 2, 2, 2, false) => 13
  | (.h31, 0, true, 2, 2, 2, false) => 8
  | (.h31, 1, false, 1, 2, 1, false) => 4
  | (.h31, 1, false, 2, 2, 2, false) => 12
  | (.h31, 1, true, 2, 1, 2, false) => 4
  | (.h31, 2, false, 2, 0, 1, false) => 0
  | (.h31, 2, false, 2, 0, 2, false) => 7
  | (.h31, 2, false, 2, 1, 1, false) => 0
  | (.h31, 2, false, 2, 1, 2, false) => 7
  | (.h31, 2, false, 2, 2, 1, false) => 0
  | (.h31, 2, false, 2, 2, 2, false) => 12
  | (.h31, 2, true, 2, 0, 1, false) => 0
  | (.h31, 2, true, 2, 0, 2, false) => 7
  | (.h32, 0, true, 2, 1, 2, false) => 8
  | (.h32, 1, true, 2, 0, 2, false) => 8
  | (.h32, 2, true, 2, 0, 0, true) => 0
  | (.h32, 2, true, 2, 0, 2, false) => 1
  | (.h33, 0, true, 2, 1, 2, false) => 10
  | (.h33, 1, true, 2, 0, 2, false) => 5
  | (.h33, 2, true, 2, 0, 2, false) => 1
  | (.h41, 0, false, 0, 2, 1, false) => 17
  | (.h41, 1, false, 1, 2, 1, false) => 0
  | (.h41, 1, false, 2, 2, 2, false) => 4
  | (.h41, 2, false, 0, 1, 0, true) => 7
  | (.h41, 2, false, 0, 2, 0, false) => 7
  | (.h41, 2, false, 0, 2, 0, true) => 7
  | (.h41, 2, false, 1, 0, 0, false) => 4
  | (.h41, 2, false, 1, 0, 0, true) => 0
  | (.h41, 2, false, 1, 1, 0, true) => 0
  | (.h41, 2, false, 1, 2, 0, false) => 0
  | (.h41, 2, false, 1, 2, 0, true) => 0
  | (.h41, 2, false, 2, 0, 0, false) => 4
  | (.h41, 2, false, 2, 0, 0, true) => 0
  | (.h41, 2, false, 2, 0, 1, false) => 6
  | (.h41, 2, false, 2, 0, 2, false) => 12
  | (.h41, 2, false, 2, 1, 0, false) => 0
  | (.h41, 2, false, 2, 1, 0, true) => 0
  | (.h41, 2, false, 2, 1, 1, false) => 6
  | (.h41, 2, false, 2, 1, 2, false) => 12
  | (.h41, 2, false, 2, 2, 0, false) => 0
  | (.h41, 2, false, 2, 2, 0, true) => 0
  | (.h41, 2, false, 2, 2, 1, false) => 6
  | (.h41, 2, false, 2, 2, 2, false) => 10
  | (.h42, 0, false, 1, 2, 2, false) => 9
  | (.h42, 0, false, 2, 2, 2, false) => 14
  | (.h42, 0, true, 2, 2, 2, false) => 16
  | (.h42, 1, false, 1, 2, 1, false) => 2
  | (.h42, 1, false, 2, 2, 2, false) => 5
  | (.h42, 1, true, 2, 1, 2, false) => 1
  | (.h42, 2, false, 1, 0, 0, false) => 1
  | (.h42, 2, false, 1, 1, 0, false) => 1
  | (.h42, 2, false, 1, 2, 0, false) => 5
  | (.h42, 2, false, 2, 0, 0, false) => 5
  | (.h42, 2, false, 2, 0, 2, false) => 7
  | (.h42, 2, false, 2, 1, 0, false) => 5
  | (.h42, 2, false, 2, 1, 2, false) => 7
  | (.h42, 2, false, 2, 2, 0, false) => 5
  | (.h42, 2, false, 2, 2, 1, false) => 8
  | (.h42, 2, false, 2, 2, 2, false) => 11
  | (.h42, 2, true, 2, 0, 0, false) => 5
  | (.h42, 2, true, 2, 0, 2, false) => 7
  | (.h43, 0, false, 1, 2, 2, false) => 2
  | (.h43, 0, false, 2, 2, 2, false) => 13
  | (.h43, 1, false, 1, 2, 1, false) => 2
  | (.h43, 1, false, 2, 2, 2, false) => 5
  | (.h43, 1, true, 2, 1, 2, false) => 13
  | (.h43, 2, false, 1, 0, 0, false) => 2
  | (.h43, 2, false, 1, 1, 0, false) => 6
  | (.h43, 2, false, 1, 2, 0, false) => 15
  | (.h43, 2, false, 2, 0, 0, false) => 2
  | (.h43, 2, false, 2, 0, 1, false) => 5
  | (.h43, 2, false, 2, 0, 2, false) => 5
  | (.h43, 2, false, 2, 1, 0, false) => 6
  | (.h43, 2, false, 2, 1, 1, false) => 5
  | (.h43, 2, false, 2, 1, 2, false) => 5
  | (.h43, 2, false, 2, 2, 0, false) => 6
  | (.h43, 2, false, 2, 2, 1, false) => 5
  | (.h43, 2, false, 2, 2, 2, false) => 5
  | (.h43, 2, true, 2, 0, 0, false) => 9
  | (.h43, 2, true, 2, 0, 0, true) => 0
  | (.h43, 2, true, 2, 0, 1, false) => 8
  | (.h43, 2, true, 2, 0, 2, false) => 14
  | (.h44, 0, false, 0, 2, 1, false) => 9
  | (.h44, 1, false, 0, 2, 0, false) => 2
  | (.h44, 2, false, 0, 1, 0, true) => 1
  | (.h44, 2, false, 0, 2, 0, true) => 5
  | (.h44, 2, true, 0, 0, 0, true) => 1
  | (.h51, 0, false, 0, 2, 1, false) => 9
  | (.h51, 1, false, 0, 2, 0, false) => 2
  | (.h51, 1, false, 1, 2, 1, false) => 2
  | (.h51, 1, true, 2, 1, 2, false) => 3
  | (.h51, 2, false, 0, 0, 0, true) => 3
  | (.h51, 2, false, 0, 1, 0, true) => 1
  | (.h51, 2, false, 0, 2, 0, false) => 16
  | (.h51, 2, false, 0, 2, 0, true) => 16
  | (.h51, 2, false, 1, 0, 0, false) => 3
  | (.h51, 2, false, 1, 1, 0, false) => 3
  | (.h51, 2, false, 1, 2, 0, false) => 0
  | (.h51, 2, false, 2, 0, 0, false) => 0
  | (.h51, 2, false, 2, 0, 1, false) => 7
  | (.h51, 2, false, 2, 0, 2, false) => 11
  | (.h51, 2, false, 2, 1, 0, false) => 0
  | (.h51, 2, false, 2, 1, 1, false) => 10
  | (.h51, 2, false, 2, 1, 2, false) => 9
  | (.h51, 2, false, 2, 2, 0, false) => 0
  | (.h51, 2, false, 2, 2, 1, false) => 8
  | (.h51, 2, true, 1, 0, 0, false) => 2
  | (.h51, 2, true, 2, 0, 0, false) => 0
  | (.h51, 2, true, 2, 0, 1, false) => 7
  | (.h51, 2, true, 2, 0, 2, false) => 11
  | (.h52, 0, false, 1, 2, 2, false) => 17
  | (.h52, 1, false, 1, 2, 1, false) => 6
  | (.h52, 1, false, 2, 2, 2, false) => 5
  | (.h52, 1, true, 2, 1, 2, false) => 1
  | (.h52, 2, false, 1, 0, 0, false) => 0
  | (.h52, 2, false, 1, 0, 0, true) => 0
  | (.h52, 2, false, 1, 1, 0, false) => 1
  | (.h52, 2, false, 1, 2, 0, false) => 5
  | (.h52, 2, false, 2, 0, 0, false) => 1
  | (.h52, 2, false, 2, 0, 0, true) => 0
  | (.h52, 2, false, 2, 0, 1, false) => 6
  | (.h52, 2, false, 2, 0, 2, false) => 5
  | (.h52, 2, false, 2, 1, 0, false) => 5
  | (.h52, 2, false, 2, 1, 1, false) => 9
  | (.h52, 2, false, 2, 1, 2, false) => 7
  | (.h52, 2, false, 2, 2, 0, false) => 5
  | (.h52, 2, false, 2, 2, 1, false) => 12
  | (.h52, 2, false, 2, 2, 2, false) => 11
  | (.h52, 2, true, 1, 0, 0, false) => 3
  | (.h52, 2, true, 2, 0, 0, false) => 6
  | (.h52, 2, true, 2, 0, 1, false) => 6
  | (.h52, 2, true, 2, 0, 2, false) => 5
  | (.h53, 0, false, 1, 2, 2, false) => 15
  | (.h53, 0, false, 2, 2, 2, false) => 13
  | (.h53, 0, true, 2, 1, 2, false) => 8
  | (.h53, 0, true, 2, 2, 2, false) => 1
  | (.h53, 1, false, 1, 2, 1, false) => 6
  | (.h53, 1, false, 2, 2, 2, false) => 5
  | (.h53, 1, true, 2, 0, 2, false) => 1
  | (.h53, 1, true, 2, 1, 2, false) => 1
  | (.h53, 2, false, 1, 0, 0, false) => 6
  | (.h53, 2, false, 1, 0, 0, true) => 0
  | (.h53, 2, false, 1, 1, 0, false) => 15
  | (.h53, 2, false, 1, 1, 0, true) => 0
  | (.h53, 2, false, 1, 2, 0, false) => 15
  | (.h53, 2, false, 2, 0, 0, false) => 6
  | (.h53, 2, false, 2, 0, 1, false) => 5
  | (.h53, 2, false, 2, 0, 2, false) => 5
  | (.h53, 2, false, 2, 1, 0, false) => 6
  | (.h53, 2, false, 2, 1, 0, true) => 0
  | (.h53, 2, false, 2, 1, 1, false) => 5
  | (.h53, 2, false, 2, 1, 2, false) => 5
  | (.h53, 2, false, 2, 2, 0, false) => 6
  | (.h53, 2, false, 2, 2, 1, false) => 5
  | (.h53, 2, false, 2, 2, 2, false) => 5
  | (.h53, 2, true, 1, 0, 0, false) => 6
  | (.h53, 2, true, 2, 0, 0, false) => 14
  | (.h53, 2, true, 2, 0, 1, false) => 5
  | (.h53, 2, true, 2, 0, 2, false) => 5
  | (.h54, 0, false, 0, 2, 1, false) => 17
  | (.h54, 1, false, 0, 2, 0, false) => 6
  | (.h54, 2, false, 0, 0, 0, true) => 3
  | (.h54, 2, false, 0, 1, 0, true) => 0
  | (.h54, 2, false, 0, 2, 0, true) => 5
  | _ => 18

private def minN (a b : ℕ) : ℕ := if Nat.ble a b then a else b
private def maxN (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN; split_ifs with h <;> simp only [Nat.ble_eq] at h <;> omega

private lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN; split_ifs with h <;> simp only [Nat.ble_eq] at h <;> omega

private def ovIF (a b c d m : ℕ) : ℕ := minN (minN b d) m - maxN a c

private lemma ovIF_eq (a b c d m : ℕ) : ovIF a b c d m = ovI a b c d m := by
  rw [ovIF, minN_eq, minN_eq, maxN_eq, ovI_eq]

private def p0Fast (c0 c1 c2 c3 c4 c5 m : ℕ) : ℕ :=
  let l1 := c0; let l2 := l1 + c1; let l3 := l2 + c2
  let l4 := l3 + c3; let l5 := l4 + c4
  let h1 := c5; let h2 := h1 + c4; let h3 := h2 + c3
  let h4 := h3 + c2; let h5 := h4 + c1
  maxN (m - maxN 0 h5) (maxN (m - maxN l1 h4) (maxN (m - maxN l2 h3)
    (maxN (m - maxN l3 h2) (maxN (m - maxN l4 h1) (m - maxN l5 0)))))

private lemma p0Fast_eq (c0 c1 c2 c3 c4 c5 : ℕ) :
    p0Fast c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2) =
      (pairCounts c0 c1 c2 c3 c4 c5 ((c0 + c1 + c2 + c3 + c4 + c5) / 2)).2.2.2.2.2 := by
  rw [pairCounts_out0_eq]; unfold p0Fast; simp only [maxN_eq]

private def pairCountsF (c0 c1 c2 c3 c4 c5 m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let l1 := c0; let l2 := l1 + c1; let l3 := l2 + c2
  let l4 := l3 + c3; let l5 := l4 + c4; let l6 := l5 + c5
  let h1 := c5; let h2 := h1 + c4; let h3 := h2 + c3
  let h4 := h3 + c2; let h5 := h4 + c1; let h6 := h5 + c0
  (ovIF 0 l1 0 h1 m,
   ovIF 0 l1 h1 h2 m + ovIF l1 l2 0 h1 m,
   ovIF 0 l1 h2 h3 m + ovIF l1 l2 h1 h2 m + ovIF l2 l3 0 h1 m,
   ovIF 0 l1 h3 h4 m + ovIF l1 l2 h2 h3 m + ovIF l2 l3 h1 h2 m + ovIF l3 l4 0 h1 m,
   ovIF 0 l1 h4 h5 m + ovIF l1 l2 h3 h4 m + ovIF l2 l3 h2 h3 m + ovIF l3 l4 h1 h2 m + ovIF l4 l5 0 h1 m,
   ovIF 0 l1 h5 h6 m + ovIF l1 l2 h4 h5 m + ovIF l2 l3 h3 h4 m + ovIF l3 l4 h2 h3 m + ovIF l4 l5 h1 h2 m + ovIF l5 l6 0 h1 m)

private lemma pairCountsF_eq (c0 c1 c2 c3 c4 c5 m : ℕ) :
    pairCountsF c0 c1 c2 c3 c4 c5 m = pairCounts c0 c1 c2 c3 c4 c5 m := by
  unfold pairCountsF pairCounts; simp only [ovIF_eq]

private def hiLoOfF (t : Tup) : HiLo :=
  if Nat.blt 0 t.1 then
    if Nat.blt 0 t.2.2.2.2 then .h51 else if Nat.blt 0 t.2.2.2.1 then .h52
    else if Nat.blt 0 t.2.2.1 then .h53 else if Nat.blt 0 t.2.1 then .h54 else .h55
  else if Nat.blt 0 t.2.1 then
    if Nat.blt 0 t.2.2.2.2 then .h41 else if Nat.blt 0 t.2.2.2.1 then .h42
    else if Nat.blt 0 t.2.2.1 then .h43 else .h44
  else if Nat.blt 0 t.2.2.1 then
    if Nat.blt 0 t.2.2.2.2 then .h31 else if Nat.blt 0 t.2.2.2.1 then .h32 else .h33
  else if Nat.blt 0 t.2.2.2.1 then
    if Nat.blt 0 t.2.2.2.2 then .h21 else .h22
  else .h11

private lemma hiLoOfF_eq (t : Tup) : hiLoOfF t = hiLoOf t := by
  unfold hiLoOfF hiLoOf; simp only [Nat.blt_eq, gt_iff_lt]

private def phiHDF (hl : HiLo) (D : ℕ) : ℕ :=
  let t0 := D / 2
  if Nat.beq t0 0 then (if Nat.beq D 0 && hl == .h43 then 2 else 1)
  else t0 + (if Nat.beq hl.hi 3 then 1 else 0)

private lemma phiHDF_eq (hl : HiLo) (D : ℕ) : phiHDF hl D = phiHD hl D := by
  unfold phiHDF phiHD
  simp only [Nat.beq_eq, Bool.and_eq_true, beq_iff_eq]

private def sgnNF (x y : ℕ) : ℕ :=
  if Nat.blt x y then 0 else if Nat.beq x y then 1 else 2

private lemma sgnNF_eq (x y : ℕ) : sgnNF x y = sgnN x y := by
  unfold sgnNF sgnN; simp only [Nat.blt_eq, Nat.beq_eq]

private def tagFnF (hl : HiLo) (B C D : ℕ) : Tag :=
  (hl, minN D 2, Nat.ble B 1, minN C 2, sgnNF B D, sgnNF C D, Nat.ble (C + 3) D)

private lemma tagFnF_eq (hl : HiLo) (B C D : ℕ) : tagFnF hl B C D = tagFn hl B C D := by
  unfold tagFnF tagFn
  simp only [minN_eq, sgnNF_eq, Prod.mk.injEq, true_and]
  constructor <;> rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

private def checkOne (hl : HiLo) (B C D : ℕ) : Bool :=
  if !validHBCDB hl B C D || inCoreB hl B C D then true
  else
    let c := countsHL hl B C D
    let A := if Nat.beq hl.hi 5 then 1 else 0
    let m := (2 * (A + B + C) + D) / 2
    let p0 := p0Fast c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
    let phi0 := phiHDF hl D
    if (if Nat.beq p0 0 then Nat.blt 2 phi0 else Nat.blt phi0 p0 || Nat.blt (p0 + 1) phi0) then true
    else
      let p := pairCountsF c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
      let u : Tup := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      let hlu := hiLoOfF u
      let Bu := p.2.2.2.2.1 + p.2.1
      let Cu := p.2.2.2.1 + p.2.2.1
      let Du := 2 * p.2.2.2.2.2 + (D % 2)
      if inCoreB hlu Bu Cu Du then true
      else if !Nat.beq (phiHDF hlu Du) phi0 then true
      else Nat.blt (rankTag (tagFnF hlu Bu Cu Du)) (rankTag (tagFnF hl B C D))

private def checkRange (K : ℕ) (P : ℕ → Bool) : Bool :=
  match K with
  | 0 => true
  | k + 1 => P k && checkRange k P

private lemma checkRange_sound {K : ℕ} {P : ℕ → Bool} (h : checkRange K P = true) :
    ∀ x < K, P x = true := by
  induction K with
  | zero => intro x hx; omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro x hx
    by_cases hxk : x = k
    · subst hxk; exact h.1
    · exact ih h.2 x (by omega)

private def checkHL (hl : HiLo) : Bool :=
  checkRange 11 fun D =>
    let lim := if Nat.blt D 6 then 2 * D + 6 else D + 6
    checkRange lim fun B =>
      checkRange lim fun C =>
        if Nat.ble 6 D && Nat.ble 7 B && Nat.ble 6 C then true
        else checkOne hl B C D

private lemma base_h11 : checkHL .h11 = true := by decide +kernel
private lemma base_h21 : checkHL .h21 = true := by decide +kernel
private lemma base_h22 : checkHL .h22 = true := by decide +kernel
private lemma base_h31 : checkHL .h31 = true := by decide +kernel
private lemma base_h32 : checkHL .h32 = true := by decide +kernel
private lemma base_h33 : checkHL .h33 = true := by decide +kernel
private lemma base_h41 : checkHL .h41 = true := by decide +kernel
private lemma base_h42 : checkHL .h42 = true := by decide +kernel
private lemma base_h43 : checkHL .h43 = true := by decide +kernel
private lemma base_h44 : checkHL .h44 = true := by decide +kernel
private lemma base_h51 : checkHL .h51 = true := by decide +kernel
private lemma base_h52 : checkHL .h52 = true := by decide +kernel
private lemma base_h53 : checkHL .h53 = true := by decide +kernel
private lemma base_h54 : checkHL .h54 = true := by decide +kernel
private lemma base_h55 : checkHL .h55 = true := by decide +kernel

private lemma base_all (hl : HiLo) {B C D : ℕ}
    (hD : D < 11)
    (hsmall : (B < D + 6 ∧ C < D + 6 ∧ ¬ (6 ≤ D ∧ 7 ≤ B ∧ 6 ≤ C)) ∨
      (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6)) :
    checkOne hl B C D = true := by
  have h : checkHL hl = true := by
    cases hl
    · exact base_h11
    · exact base_h21
    · exact base_h22
    · exact base_h31
    · exact base_h32
    · exact base_h33
    · exact base_h41
    · exact base_h42
    · exact base_h43
    · exact base_h44
    · exact base_h51
    · exact base_h52
    · exact base_h53
    · exact base_h54
    · exact base_h55
  have hD1 := checkRange_sound h D hD
  dsimp only at hD1
  have hB : B < (if Nat.blt D 6 then 2 * D + 6 else D + 6) := by
    by_cases h6 : D < 6
    · have : Nat.blt D 6 = true := Nat.blt_eq.mpr h6
      rw [this, if_pos rfl]; omega
    · have : Nat.blt D 6 = false := by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h6
      rw [this, if_neg Bool.false_ne_true]; omega
  have hC : C < (if Nat.blt D 6 then 2 * D + 6 else D + 6) := by
    by_cases h6 : D < 6
    · have : Nat.blt D 6 = true := Nat.blt_eq.mpr h6
      rw [this, if_pos rfl]; omega
    · have : Nat.blt D 6 = false := by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h6
      rw [this, if_neg Bool.false_ne_true]; omega
  have h1 := checkRange_sound (checkRange_sound hD1 B hB) C hC
  have hf : (Nat.ble 6 D && Nat.ble 7 B && Nat.ble 6 C) = false := by
    rw [Bool.eq_false_iff]; intro ht
    simp only [Bool.and_eq_true, Nat.ble_eq] at ht
    omega
  simpa only [hf, Bool.false_eq_true, ↓reduceIte] using h1

private lemma phiHD_skip_false {hl hlu : HiLo} {p0 D : ℕ}
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D) :
    (if Nat.beq p0 0 then Nat.blt 2 (phiHD hl D)
     else Nat.blt (phiHD hl D) p0 || Nat.blt (p0 + 1) (phiHD hl D)) = false := by
  set φ := phiHD hl D
  dsimp only [phiHD] at hphi
  have hdiv : (2 * p0 + D % 2) / 2 = p0 := by omega
  rw [hdiv] at hphi
  by_cases hpz : p0 = 0
  · subst hpz
    have hφ : φ ≤ 2 := by
      change _ = φ at hphi
      simp only [↓reduceIte] at hphi
      split_ifs at hphi <;> omega
    rw [show Nat.beq 0 0 = true from rfl, if_pos rfl]
    change Nat.blt 2 φ = false
    exact Bool.eq_false_iff.mpr (by intro h; rw [Nat.blt_eq] at h; omega)
  · have hφ : p0 ≤ φ ∧ φ ≤ p0 + 1 := by
      change _ = φ at hphi
      simp only [hpz, ↓reduceIte] at hphi
      split_ifs at hphi <;> omega
    have hne : Nat.beq p0 0 = false := by
      rw [Bool.eq_false_iff]; simpa [Nat.beq_eq] using hpz
    rw [hne, if_neg Bool.false_ne_true]
    change (Nat.blt φ p0 || Nat.blt (p0 + 1) φ) = false
    rw [Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr (by intro h; rw [Nat.blt_eq] at h; omega),
      Bool.eq_false_iff.mpr (by intro h; rw [Nat.blt_eq] at h; omega)⟩

private lemma rank_lt_of_small {hl : HiLo} {B C D : ℕ}
    (hD : D < 11)
    (hsmall : (B < D + 6 ∧ C < D + 6 ∧ ¬ (6 ≤ D ∧ 7 ≤ B ∧ 6 ≤ C)) ∨
      (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6))
    (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D) :
    let p := outCountsHL hl B C D
    let u : Tup := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
    let hlu := hiLoOf u
    let Bu := p.2.2.2.2.1 + p.2.1
    let Cu := p.2.2.2.1 + p.2.2.1
    let Du := 2 * p.2.2.2.2.2 + (D % 2)
    ¬ inCore hlu Bu Cu Du → phiHD hlu Du = phiHD hl D →
    rankTag (tagFn hlu Bu Cu Du) < rankTag (tagFn hl B C D) := by
  intro p u hlu Bu Cu Du hc' hphi
  have h1 := base_all hl hD hsmall
  unfold checkOne at h1
  have hvB : validHBCDB hl B C D = true := (validHBCDB_eq_true hl B C D).mpr hv
  have hcB : inCoreB hl B C D = false :=
    Bool.eq_false_iff.mpr fun h => hc ((inCoreB_eq_true hl B C D).mp h)
  have hc'B : inCoreB hlu Bu Cu Du = false :=
    Bool.eq_false_iff.mpr fun h => hc' ((inCoreB_eq_true hlu Bu Cu Du).mp h)
  have hphiB : (!Nat.beq (phiHD hlu Du) (phiHD hl D)) = false := by rw [hphi]; simp
  have hAeq : (if Nat.beq hl.hi 5 then 1 else 0) = (if hl.hi = 5 then 1 else 0) := by
    cases hl <;> rfl
  have hcsum := countsHL_sum hv
  have hpF : pairCountsF (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if Nat.beq hl.hi 5 then 1 else 0) + B + C) + D) / 2) = p := by
    rw [hAeq, pairCountsF_eq]; rfl
  have hp0F : p0Fast (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if Nat.beq hl.hi 5 then 1 else 0) + B + C) + D) / 2) = p.2.2.2.2.2 := by
    rw [hAeq, ← hcsum, p0Fast_eq]; dsimp only [p, outCountsHL]; rw [hcsum]
  have hskip := phiHD_skip_false (hl := hl) (hlu := hlu) (p0 := p.2.2.2.2.2) (D := D) hphi
  dsimp only at h1
  simp only [phiHDF_eq, hiLoOfF_eq, tagFnF_eq] at h1
  rw [hp0F, hpF] at h1
  dsimp only [hlu, Bu, Cu, Du, u] at hc'B hphiB
  rw [hvB, hcB, hskip, hc'B, hphiB] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq] at h1
  exact h1

private def pTup (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Tup :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)

private def pB (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := p.2.2.2.2.1 + p.2.1
private def pC (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := p.2.2.2.1 + p.2.2.1
private def pD (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (D : ℕ) : ℕ := 2 * p.2.2.2.2.2 + D % 2

private lemma outCountsHL_dec_100 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl (B - 1) C D) (hB : 1 ≤ B)
    (h1 : 1 ≤ (countsHL hl B C D).2.1) (h4 : 1 ≤ (countsHL hl B C D).2.2.2.2.1)
    (hov : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 1 4) :
    let p := outCountsHL hl B C D
    outCountsHL hl (B - 1) C D =
      (p.1, p.2.1, p.2.2.1 - 1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_14 h1 h4 (by omega) hov
  have heqc : countsHL hl (B - 1) C D =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1 - 1, (countsHL hl B C D).2.2.1,
       (countsHL hl B C D).2.2.2.1, (countsHL hl B C D).2.2.2.2.1 - 1,
       (countsHL hl B C D).2.2.2.2.2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + (B - 1) + C) + D) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 1 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_010 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl B (C - 1) D) (hC : 1 ≤ C)
    (h2 : 1 ≤ (countsHL hl B C D).2.2.1) (h3 : 1 ≤ (countsHL hl B C D).2.2.2.1)
    (hov : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 3) :
    let p := outCountsHL hl B C D
    outCountsHL hl B (C - 1) D =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1 - 1, p.2.2.2.2.2) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_23 h2 h3 (by omega) hov
  have heqc : countsHL hl B (C - 1) D =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1, (countsHL hl B C D).2.2.1 - 1,
       (countsHL hl B C D).2.2.2.1 - 1, (countsHL hl B C D).2.2.2.2.1,
       (countsHL hl B C D).2.2.2.2.2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + B + (C - 1)) + D) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 1 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_002 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl B C (D - 2)) (hD : 2 ≤ D)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 5 5) :
    let p := outCountsHL hl B C D
    outCountsHL hl B C (D - 2) =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_55 h5 (by omega) hov
  have heqc : countsHL hl B C (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1, (countsHL hl B C D).2.2.1,
       (countsHL hl B C D).2.2.2.1, (countsHL hl B C D).2.2.2.2.1,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 1 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_202 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl (B - 2) C (D - 2)) (hB : 2 ≤ B) (hD : 2 ≤ D)
    (h1 : 2 ≤ (countsHL hl B C D).2.1) (h4 : 2 ≤ (countsHL hl B C D).2.2.2.2.1)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov15 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 1 5)
    (hov44 : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 4 4) :
    let p := outCountsHL hl B C D
    outCountsHL hl (B - 2) C (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_202 h1 h4 h5 (by omega) hov15 hov44
  have heqc : countsHL hl (B - 2) C (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1 - 2, (countsHL hl B C D).2.2.1,
       (countsHL hl B C D).2.2.2.1, (countsHL hl B C D).2.2.2.2.1 - 2,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + (B - 2) + C) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 3 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_022 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl B (C - 2) (D - 2)) (hC : 2 ≤ C) (hD : 2 ≤ D)
    (h2 : 2 ≤ (countsHL hl B C D).2.2.1) (h3 : 2 ≤ (countsHL hl B C D).2.2.2.1)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov25 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 5)
    (hov33 : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 3 3) :
    let p := outCountsHL hl B C D
    outCountsHL hl B (C - 2) (D - 2) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_022 h2 h3 h5 (by omega) hov25 hov33
  have heqc : countsHL hl B (C - 2) (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1, (countsHL hl B C D).2.2.1 - 2,
       (countsHL hl B C D).2.2.2.1 - 2, (countsHL hl B C D).2.2.2.2.1,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + B + (C - 2)) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 3 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_222 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl (B - 2) (C - 2) (D - 2))
    (hB : 2 ≤ B) (hC : 2 ≤ C) (hD : 2 ≤ D)
    (h1 : 2 ≤ (countsHL hl B C D).2.1) (h2 : 2 ≤ (countsHL hl B C D).2.2.1)
    (h3 : 2 ≤ (countsHL hl B C D).2.2.2.1) (h4 : 2 ≤ (countsHL hl B C D).2.2.2.2.1)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov15 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 1 5)
    (hov24 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 4)
    (hov33 : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 3 3) :
    let p := outCountsHL hl B C D
    outCountsHL hl (B - 2) (C - 2) (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1 - 2, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_222 h1 h2 h3 h4 h5 (by omega) hov15 hov24 hov33
  have heqc : countsHL hl (B - 2) (C - 2) (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1 - 2, (countsHL hl B C D).2.2.1 - 2,
       (countsHL hl B C D).2.2.2.1 - 2, (countsHL hl B C D).2.2.2.2.1 - 2,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + (B - 2) + (C - 2)) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 5 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_402 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl (B - 4) C (D - 2)) (hB : 4 ≤ B) (hD : 2 ≤ D)
    (h1 : 4 ≤ (countsHL hl B C D).2.1) (h4 : 4 ≤ (countsHL hl B C D).2.2.2.2.1)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov14 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 1 4)
    (hov15 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 1 5)
    (hov44 : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 4 4) :
    let p := outCountsHL hl B C D
    outCountsHL hl (B - 4) C (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_402 h1 h4 h5 (by omega) hov14 hov15 hov44
  have heqc : countsHL hl (B - 4) C (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1 - 4, (countsHL hl B C D).2.2.1,
       (countsHL hl B C D).2.2.2.1, (countsHL hl B C D).2.2.2.2.1 - 4,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + (B - 4) + C) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 5 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

private lemma outCountsHL_dec_042 {hl : HiLo} {B C D : ℕ}
    (hv : validHBCD hl B C D) (hv2 : validHBCD hl B (C - 4) (D - 2)) (hC : 4 ≤ C) (hD : 2 ≤ D)
    (h2 : 4 ≤ (countsHL hl B C D).2.2.1) (h3 : 4 ≤ (countsHL hl B C D).2.2.2.1)
    (h5 : 2 ≤ (countsHL hl B C D).2.2.2.2.2)
    (hov23 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 3)
    (hov25 : 2 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 5)
    (hov33 : 1 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 3 3) :
    let p := outCountsHL hl B C D
    outCountsHL hl B (C - 4) (D - 2) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1 - 2, p.2.2.2.2.2 - 1) := by
  have hs := countsHL_sum hv
  have hdec := pairCounts_dec_042 h2 h3 h5 (by omega) hov23 hov25 hov33
  have heqc : countsHL hl B (C - 4) (D - 2) =
      ((countsHL hl B C D).1, (countsHL hl B C D).2.1, (countsHL hl B C D).2.2.1 - 4,
       (countsHL hl B C D).2.2.2.1 - 4, (countsHL hl B C D).2.2.2.2.1,
       (countsHL hl B C D).2.2.2.2.2 - 2) := by
    cases hl <;> simp [validHBCD, countsHL] at hv hv2 ⊢ <;> omega
  have heqm : (2 * ((if hl.hi = 5 then 1 else 0) + B + (C - 4)) + (D - 2)) / 2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 - 5 := by omega
  dsimp only [outCountsHL]
  rw [heqc, heqm]
  exact hdec

-- Algebraic `hiLoOf` preservation helper when positive entries remain positive!
private lemma hiLoOf_eq_of_pos_iff {a b : Tup}
    (h5 : a.1 > 0 ↔ b.1 > 0) (h4 : a.2.1 > 0 ↔ b.2.1 > 0)
    (h3 : a.2.2.1 > 0 ↔ b.2.2.1 > 0) (h2 : a.2.2.2.1 > 0 ↔ b.2.2.2.1 > 0)
    (h1 : a.2.2.2.2 > 0 ↔ b.2.2.2.2 > 0) :
    hiLoOf a = hiLoOf b := by
  unfold hiLoOf
  simp only [h5, h4, h3, h2, h1]

-- Fast algebraic lemma: `outCountsHL` entry lower bounds from `ovAt`!
private lemma out_ge_ovAt (c0 c1 c2 c3 c4 c5 m : ℕ) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    ovAt c0 c1 c2 c3 c4 c5 m 1 5 ≤ p.2.1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 1 4 + ovAt c0 c1 c2 c3 c4 c5 m 2 5 ≤ p.2.2.1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 2 4 ≤ p.2.2.2.1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 2 3 ≤ p.2.2.2.2.1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 3 3 ≤ p.2.2.2.2.2 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 4 4 ≤ p.2.2.2.2.2 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 5 5 ≤ p.2.2.2.2.2 := by
  simp only [pairCounts_eq_ovAt]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

-- Helper: `phiHD` equality implies `p0` bounds!
private lemma p0_bounds_of_phiHD_eq {hl hlu : HiLo} {p0 D : ℕ}
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D) :
    (D ≤ 1 → p0 ≤ 2) ∧ (2 ≤ D → p0 ≤ D / 2 + 1) ∧ (5 ≤ D → D / 2 ≤ p0 + 1) := by
  dsimp only [phiHD] at hphi
  have hd : (2 * p0 + D % 2) / 2 = p0 := by omega
  rw [hd] at hphi
  split_ifs at hphi <;> omega

private lemma p0_ge_of_hi_ne_3 {hl hlu : HiLo} {p0 D : ℕ}
    (hD : 5 ≤ D) (hne : hlu.hi ≠ 3)
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D) : D / 2 ≤ p0 := by
  dsimp only [phiHD] at hphi
  have hd : (2 * p0 + D % 2) / 2 = p0 := by omega
  rw [hd] at hphi
  split_ifs at hphi <;> omega

private lemma hiLoOf_hi_ne_3_of_p4 {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : 1 ≤ p.1 + p.2.1) : (hiLoOf (pTup p)).hi ≠ 3 := by
  rcases p with ⟨p5, p4, p3, p2, p1, p0⟩
  dsimp only [pTup] at *
  have hhi := (hiLoOf_hi_lo (t := (p5, p4, p3, p2, p1)) (by dsimp only [tupSum]; omega)).1
  rw [hhi]; unfold hiOf; dsimp only; split_ifs <;> omega

-- Helper: `out0` from `countsHL` satisfies `p0 = max_d (m - max L_d H_d)`!
private lemma outCountsHL_p0 {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) :
    let c := countsHL hl B C D
    let m := (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2
    (outCountsHL hl B C D).2.2.2.2.2 =
      max (m - max 0 (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 5))
      (max (m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1)
                    (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 4))
      (max (m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2)
                    (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3))
      (max (m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3)
                    (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2))
      (max (m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 4)
                    (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1))
           (m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 5) 0))))) := by
  have hs := countsHL_sum hv
  have h := pairCounts_out0_eq (countsHL hl B C D).1 (countsHL hl B C D).2.1
    (countsHL hl B C D).2.2.1 (countsHL hl B C D).2.2.2.1
    (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
  dsimp only at h
  rw [hs] at h
  simpa [outCountsHL, lowC, highC] using h

private lemma outCountsHL_p0_le_one {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D)
    (hD : D ≤ 1) : (outCountsHL hl B C D).2.2.2.2.2 ≤ 1 := by
  rw [outCountsHL_p0 hv]
  cases hl <;> (
    simp only [validHBCD, countsHL, lowC, highC, HiLo.hi, Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
    simp only [Nat.max_le]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

private lemma outCountsHL_sum {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) :
    let p := outCountsHL hl B C D
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2 =
      (2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2 := by
  have hs := countsHL_sum hv
  have h := pairCounts_sum (countsHL hl B C D).1 (countsHL hl B C D).2.1
    (countsHL hl B C D).2.2.1 (countsHL hl B C D).2.2.2.1
    (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
  dsimp only at h
  rw [hs] at h
  exact h

-- Key coarse consequence of `phiHD` preservation when `D >= 4`: one of `d = 5, 4, 3` attains `p0`!
private lemma phiHD_eq_trichotomy {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D)
    (hD : 4 ≤ D)
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D) :
    B + C ≤ 2 ∨ (C ≤ 2 ∧ D ≤ B + 3) ∨ D ≤ C + 3 := by
  by_cases hD5 : 5 ≤ D
  · have hp0 := outCountsHL_p0 hv
    have hb := (p0_bounds_of_phiHD_eq hphi).2.2 hD5
    have hge : D / 2 - 1 ≤ (outCountsHL hl B C D).2.2.2.2.2 := by omega
    rw [hp0] at hge
    clear hp0 hb hphi
    cases hl <;> (
      simp only [validHBCD, countsHL, lowC, highC, HiLo.hi, Nat.reduceEqDiff, ite_false, ite_true] at hv hge
      simp only [le_max_iff] at hge
      rcases hge with h | h | h | h | h | h <;> omega)
  · omega

-- Exact algebraic preservation lemmas for the 8 rays (zero `pairCounts` unfolding inside!).
private lemma pres_002 {hl hlu : HiLo} {D p4 p3 p2 p1 p0 : ℕ}
    (hD : 4 ≤ D) (hDu : 4 ≤ 2 * p0 + D % 2)
    (hBu : p1 + p4 + 3 ≤ 2 * p0 + D % 2) (hCu : p2 + p3 + 5 ≤ 2 * p0 + D % 2)
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D) :
    let Du2 := 2 * (p0 - 1) + (D - 2) % 2
    ¬ inCore hlu (p1 + p4) (p2 + p3) Du2 ∧
    phiHD hlu Du2 = phiHD hl (D - 2) ∧
    tagFn hlu (p1 + p4) (p2 + p3) Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro Du2
  have hmod : (D - 2) % 2 = D % 2 := by omega
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or]; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e4 : (if p1 + p4 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e4, e5, e6]

private lemma pres_222 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hD : 4 ≤ D) (hp4 : 3 ≤ p4) (hp2 : 3 ≤ p2)
    (hDu : 4 ≤ 2 * p0 + D % 2) (hBu : 4 ≤ p1 + p4) (hCu : 4 ≤ p2 + p3) :
    let p' := (p5, p4 - 2, p3, p2 - 2, p1, p0 - 1)
    let Du2 := pD p' (D - 2)
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl (D - 2) ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl (by dsimp only; omega) Iff.rfl (by dsimp only; omega) Iff.rfl
  have hBu2 : pB p' = (p1 + p4) - 2 := by dsimp only [pB, p']; omega
  have hCu2 : pC p' = (p2 + p3) - 2 := by dsimp only [pC, p']; omega
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2, pD, p']; omega
  rw [hhl2, hBu2, hCu2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e2 : decide (p1 + p4 - 2 ≤ 1) = decide (p1 + p4 ≤ 1) := by simp only [decide_eq_decide]; omega
    have e3 : min (p2 + p3 - 2) 2 = min (p2 + p3) 2 := by omega
    have e4 : (if p1 + p4 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 - 2 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e2, e3, e4, e5, e6]

private lemma pres_402 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hD : 4 ≤ D) (hp4 : 3 ≤ p4) (hp3 : 3 ≤ p3)
    (hDu : 4 ≤ 2 * p0 + D % 2) (hBu : 4 ≤ p1 + p4) (hCu : 4 ≤ p2 + p3) :
    let p' := (p5, p4 - 2, p3 - 2, p2, p1, p0 - 1)
    let Du2 := pD p' (D - 2)
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl (D - 2) ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl (by dsimp only; omega) (by dsimp only; omega) Iff.rfl Iff.rfl
  have hBu2 : pB p' = (p1 + p4) - 2 := by dsimp only [pB, p']; omega
  have hCu2 : pC p' = (p2 + p3) - 2 := by dsimp only [pC, p']; omega
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2, pD, p']; omega
  rw [hhl2, hBu2, hCu2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e2 : decide (p1 + p4 - 2 ≤ 1) = decide (p1 + p4 ≤ 1) := by simp only [decide_eq_decide]; omega
    have e3 : min (p2 + p3 - 2) 2 = min (p2 + p3) 2 := by omega
    have e4 : (if p1 + p4 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 - 2 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e2, e3, e4, e5, e6]

private lemma pres_042 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hD : 4 ≤ D) (hp3 : 3 ≤ p3 ∨ 1 ≤ p4) (hp3ge : 2 ≤ p3) (hp1 : 3 ≤ p1)
    (hDu : 4 ≤ 2 * p0 + D % 2) (hBu : 4 ≤ p1 + p4) (hCu : 4 ≤ p2 + p3) :
    let p' := (p5, p4, p3 - 2, p2, p1 - 2, p0 - 1)
    let Du2 := pD p' (D - 2)
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl (D - 2) ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]
    dsimp only [hiLoOf, pTup, p']
    have h1a : p1 - 2 > 0 := by omega
    have h1b : p1 > 0 := by omega
    simp only [h1a, h1b, ↓reduceIte]
    rcases hp3 with h | h
    · have h3a : p3 - 2 > 0 := by omega
      have h3b : p3 > 0 := by omega
      simp only [h3a, h3b, ↓reduceIte]
    · have h4 : p4 > 0 := by omega
      simp only [h4, ↓reduceIte]
  have hBu2 : pB p' = (p1 + p4) - 2 := by dsimp only [pB, p']; omega
  have hCu2 : pC p' = (p2 + p3) - 2 := by dsimp only [pC, p']; omega
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2, pD, p']; omega
  rw [hhl2, hBu2, hCu2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e2 : decide (p1 + p4 - 2 ≤ 1) = decide (p1 + p4 ≤ 1) := by simp only [decide_eq_decide]; omega
    have e3 : min (p2 + p3 - 2) 2 = min (p2 + p3) 2 := by omega
    have e4 : (if p1 + p4 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 - 2 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e2, e3, e4, e5, e6]

private lemma pres_202 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hD : 4 ≤ D) (hp4 : 3 ≤ p4)
    (hDu : 4 ≤ 2 * p0 + D % 2) (hBu : 4 ≤ p1 + p4) (hCu : p2 + p3 + 5 ≤ 2 * p0 + D % 2) :
    let p' := (p5, p4 - 2, p3, p2, p1, p0 - 1)
    let Du2 := pD p' (D - 2)
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl (D - 2) ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl (by dsimp only; omega) Iff.rfl Iff.rfl Iff.rfl
  have hBu2 : pB p' = (p1 + p4) - 2 := by dsimp only [pB, p']; omega
  have hCu2 : pC p' = p2 + p3 := rfl
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2, pD, p']; omega
  rw [hhl2, hBu2, hCu2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or]; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e2 : decide (p1 + p4 - 2 ≤ 1) = decide (p1 + p4 ≤ 1) := by simp only [decide_eq_decide]; omega
    have e4 : (if p1 + p4 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e2, e4, e5, e6]

private lemma pres_022 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hD : 4 ≤ D) (hp3 : 3 ≤ p3)
    (hDu : 4 ≤ 2 * p0 + D % 2) (hCu : 4 ≤ p2 + p3) (hBu : p1 + p4 + 3 ≤ 2 * p0 + D % 2) :
    let p' := (p5, p4, p3 - 2, p2, p1, p0 - 1)
    let Du2 := pD p' (D - 2)
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl (D - 2) ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl Iff.rfl (by dsimp only; omega) Iff.rfl Iff.rfl
  have hBu2 : pB p' = p1 + p4 := rfl
  have hCu2 : pC p' = (p2 + p3) - 2 := by dsimp only [pC, p']; omega
  have hDu2 : Du2 = (2 * p0 + D % 2) - 2 := by dsimp only [Du2, pD, p']; omega
  rw [hhl2, hBu2, hCu2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDu2]
    cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · dsimp only [phiHD] at hphi ⊢
    have h1 : (2 * p0 + D % 2) / 2 = p0 := by omega
    have h2 : Du2 / 2 = p0 - 1 := by omega
    have h3 : (D - 2) / 2 = D / 2 - 1 := by omega
    rw [h1] at hphi; rw [h2, h3]
    split_ifs at hphi ⊢ <;> omega
  · unfold tagFn sgnN
    rw [hDu2]
    have e1 : min (2 * p0 + D % 2 - 2) 2 = min (2 * p0 + D % 2) 2 := by omega
    have e3 : min (p2 + p3 - 2) 2 = min (p2 + p3) 2 := by omega
    have e4 : (if p1 + p4 < 2 * p0 + D % 2 - 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e5 : (if p2 + p3 - 2 < 2 * p0 + D % 2 - 2 then 0 else if p2 + p3 - 2 = 2 * p0 + D % 2 - 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      split_ifs <;> omega
    have e6 : decide (p2 + p3 - 2 + 3 ≤ 2 * p0 + D % 2 - 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; omega
    rw [e1, e3, e4, e5, e6]

private lemma pres_100 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hp3 : 2 ≤ p3) (hCu : 3 ≤ p2 + p3)
    (hgap : (2 * p0 + D % 2) + 2 ≤ p2 + p3 ∨ (p2 + p3) + 3 ≤ 2 * p0 + D % 2) :
    let p' := (p5, p4, p3 - 1, p2, p1, p0)
    let Du2 := pD p' D
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl D ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl Iff.rfl (by dsimp only; omega) Iff.rfl Iff.rfl
  have hBu2 : pB p' = p1 + p4 := rfl
  have hCu2 : pC p' = (p2 + p3) - 1 := by dsimp only [pC, p']; omega
  have hDu2 : Du2 = 2 * p0 + D % 2 := rfl
  rw [hhl2, hBu2, hCu2, hDu2]
  refine ⟨?_, hphi, ?_⟩
  · cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · unfold tagFn sgnN
    have e3 : min (p2 + p3 - 1) 2 = min (p2 + p3) 2 := by omega
    have e5 : (if p2 + p3 - 1 < 2 * p0 + D % 2 then 0 else if p2 + p3 - 1 = 2 * p0 + D % 2 then 1 else 2) =
      (if p2 + p3 < 2 * p0 + D % 2 then 0 else if p2 + p3 = 2 * p0 + D % 2 then 1 else 2) := by
      rcases hgap with h | h <;> (split_ifs <;> omega)
    have e6 : decide (p2 + p3 - 1 + 3 ≤ 2 * p0 + D % 2) = decide (p2 + p3 + 3 ≤ 2 * p0 + D % 2) := by
      simp only [decide_eq_decide]; rcases hgap with h | h <;> omega
    rw [e3, e5, e6]

private lemma pres_010 {hl hlu : HiLo} {D p5 p4 p3 p2 p1 p0 : ℕ}
    (hhlu : hlu = hiLoOf (p5, p4, p3, p2, p1))
    (hc' : ¬ inCore hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2))
    (hphi : phiHD hlu (2 * p0 + D % 2) = phiHD hl D)
    (hp1 : 2 ≤ p1) (hBu : 3 ≤ p1 + p4)
    (hgap : (2 * p0 + D % 2) + 2 ≤ p1 + p4 ∨ (p1 + p4) + 1 ≤ 2 * p0 + D % 2) :
    let p' := (p5, p4, p3, p2, p1 - 1, p0)
    let Du2 := pD p' D
    ¬ inCore (hiLoOf (pTup p')) (pB p') (pC p') Du2 ∧
    phiHD (hiLoOf (pTup p')) Du2 = phiHD hl D ∧
    tagFn (hiLoOf (pTup p')) (pB p') (pC p') Du2 = tagFn hlu (p1 + p4) (p2 + p3) (2 * p0 + D % 2) := by
  intro p' Du2
  have hhl2 : hiLoOf (pTup p') = hlu := by
    rw [hhlu]; dsimp only [pTup, p']
    exact hiLoOf_eq_of_pos_iff Iff.rfl Iff.rfl Iff.rfl Iff.rfl (by dsimp only; omega)
  have hBu2 : pB p' = (p1 + p4) - 1 := by dsimp only [pB, p']; omega
  have hCu2 : pC p' = p2 + p3 := rfl
  have hDu2 : Du2 = 2 * p0 + D % 2 := rfl
  rw [hhl2, hBu2, hCu2, hDu2]
  refine ⟨?_, hphi, ?_⟩
  · cases hlu <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc' ⊢; first | exact not_false | omega)
  · unfold tagFn sgnN
    have e2 : decide (p1 + p4 - 1 ≤ 1) = decide (p1 + p4 ≤ 1) := by simp only [decide_eq_decide]; omega
    have e4 : (if p1 + p4 - 1 < 2 * p0 + D % 2 then 0 else if p1 + p4 - 1 = 2 * p0 + D % 2 then 1 else 2) =
      (if p1 + p4 < 2 * p0 + D % 2 then 0 else if p1 + p4 = 2 * p0 + D % 2 then 1 else 2) := by
      rcases hgap with h | h <;> (split_ifs <;> omega)
    rw [e2, e4]

-- Exact `tagFn` input preservation helper (pure `omega`!).
private lemma tagFn_in_pres {hl : HiLo} {B C D B2 C2 D2 : ℕ}
    (hd : min D2 2 = min D 2) (hb : decide (B2 ≤ 1) = decide (B ≤ 1))
    (hc : min C2 2 = min C 2) (hsb : sgnN B2 D2 = sgnN B D)
    (hsc : sgnN C2 D2 = sgnN C D) (hdc : decide (C2 + 3 ≤ D2) = decide (C + 3 ≤ D)) :
    tagFn hl B2 C2 D2 = tagFn hl B C D := by
  unfold tagFn; rw [hd, hb, hc, hsb, hsc, hdc]

-- Helper: upper bound on `pB` and `pC` when specific `ovAt`s vanish!
private lemma ovAt_le_left_c (c0 c1 c2 c3 c4 c5 m : ℕ) :
    ovAt c0 c1 c2 c3 c4 c5 m 0 5 ≤ c0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 0 4 ≤ c0 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 0 3 ≤ c0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 0 2 ≤ c0 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 0 1 ≤ c0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 1 5 ≤ c1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 1 4 ≤ c1 ∧ ovAt c0 c1 c2 c3 c4 c5 m 1 3 ≤ c1 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 1 2 ≤ c1 ∧ ovAt c0 c1 c2 c3 c4 c5 m 2 5 ≤ c2 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 2 4 ≤ c2 ∧ ovAt c0 c1 c2 c3 c4 c5 m 2 3 ≤ c2 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 3 5 ≤ c3 ∧ ovAt c0 c1 c2 c3 c4 c5 m 3 4 ≤ c3 ∧
    ovAt c0 c1 c2 c3 c4 c5 m 4 5 ≤ c4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [ovAt, ovI_eq, lowC, highC]; omega)

private lemma ovAt_add_adj_le (c0 c1 c2 c3 c4 c5 m : ℕ) :
    ovAt c0 c1 c2 c3 c4 c5 m 2 5 + ovAt c0 c1 c2 c3 c4 c5 m 2 4 ≤ c2 := by
  simp only [ovAt, ovI_eq, lowC, highC]; omega

private lemma ov33_eq_p0 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (h : ovAt c0 c1 c2 c3 c4 c5 m 0 0 = 0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 1 1 = 0 ∧
      ovAt c0 c1 c2 c3 c4 c5 m 2 2 = 0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 4 4 = 0 ∧
      ovAt c0 c1 c2 c3 c4 c5 m 5 5 = 0) :
    ovAt c0 c1 c2 c3 c4 c5 m 3 3 = (pairCounts c0 c1 c2 c3 c4 c5 m).2.2.2.2.2 := by
  rw [pairCounts_eq_ovAt]; dsimp only; omega

private lemma ov44_eq_p0 {c0 c1 c2 c3 c4 c5 m : ℕ}
    (h : ovAt c0 c1 c2 c3 c4 c5 m 0 0 = 0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 1 1 = 0 ∧
      ovAt c0 c1 c2 c3 c4 c5 m 2 2 = 0 ∧ ovAt c0 c1 c2 c3 c4 c5 m 3 3 = 0 ∧
      ovAt c0 c1 c2 c3 c4 c5 m 5 5 = 0) :
    ovAt c0 c1 c2 c3 c4 c5 m 4 4 = (pairCounts c0 c1 c2 c3 c4 c5 m).2.2.2.2.2 := by
  rw [pairCounts_eq_ovAt]; dsimp only; omega

private def HasSmallerStep (hl : HiLo) (B C D : ℕ) : Prop :=
  let p := outCountsHL hl B C D
  ∃ B2 C2 D2, B2 + C2 + D2 < B + C + D ∧
    validHBCD hl B2 C2 D2 ∧ ¬ inCore hl B2 C2 D2 ∧
    tagFn hl B2 C2 D2 = tagFn hl B C D ∧
    let p2 := outCountsHL hl B2 C2 D2
    ¬ inCore (hiLoOf (pTup p2)) (pB p2) (pC p2) (pD p2 D2) ∧
    phiHD (hiLoOf (pTup p2)) (pD p2 D2) = phiHD hl D2 ∧
    tagFn (hiLoOf (pTup p2)) (pB p2) (pC p2) (pD p2 D2) =
      tagFn (hiLoOf (pTup p)) (pB p) (pC p) (pD p D)

private lemma rank_br1 {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hbr1 : B + C + 5 ≤ D) (hD11 : 11 ≤ D) : HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hpsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2 = m := outCountsHL_sum hv
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hBC2 : B + C ≤ 2 := by
    have := phiHD_eq_trichotomy hv (by omega) hphi; omega
  have hv2 : validHBCD hl B C (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl B C (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl B C (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) rfl rfl (by unfold sgnN; split_ifs <;> omega)
      (by unfold sgnN; split_ifs <;> omega) (by simp only [decide_eq_decide]; omega)
  have h5 : 2 ≤ c.2.2.2.2.2 := by cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hov : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 := by
    cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
      Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
  have hdec : outCountsHL hl B C (D - 2) =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_002 hv hv2 (by omega) h5 hov
  refine ⟨B, C, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  dsimp only [pTup, pB, pC, pD]
  have hp0lb : D / 2 - 1 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hsum_le : p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 ≤ 4 := by
    have : A ≤ 1 := by dsimp only [A]; split_ifs <;> omega
    dsimp only [m] at hpsum; omega
  exact pres_002 (by omega) (by omega) (by omega) (by omega) hphi

set_option maxHeartbeats 400000 in
private lemma rank_br2 {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hB7 : 7 ≤ B ∨ (hl = .h52 ∧ 5 ≤ B ∧ D ≤ C))
    (hC6 : 6 ≤ C) (hD6 : 6 ≤ D) (hBD : B ≤ D + 6) (hCD : C ≤ D + 6) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hB5 : 5 ≤ B := by rcases hB7 with h | ⟨_, h, _⟩ <;> omega
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have htri := phiHD_eq_trichotomy hv (by omega) hphi
  have hCD3 : D ≤ C + 3 := by omega
  have hv2 : validHBCD hl (B - 2) (C - 2) (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl (B - 2) (C - 2) (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl (B - 2) (C - 2) (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) (by simp only [decide_eq_decide]; omega) (by omega)
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 2 ≤ c.2.1 ∧ 2 ≤ c.2.2.1 ∧ 2 ≤ c.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
      3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true, reduceCtorEq, false_and, or_false, true_and] at hv hB7 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have hov15 := hovs.1
  have hov24 := hovs.2.1
  have hov24_25 := hovs.2.2.1
  have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
    ov33_eq_p0 hovs.2.2.2
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov33 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by omega
  have hdec : outCountsHL hl (B - 2) (C - 2) (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1 - 2, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_222 hv hv2 (by omega) (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2
      (le_trans (by decide : 2 ≤ 4) hov15) (le_trans (by decide : 2 ≤ 3) hov24) hov33
  refine ⟨B - 2, C - 2, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  exact pres_222 rfl hc' hphi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 400000 in
private lemma rank_br3a {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hbr3 : D + 6 ≤ B) (hD6 : 6 ≤ D) (hC5 : C ≤ 5) (hBDlo : 2 * D ≤ B + 5) (hBDhi : B ≤ 2 * D + 5) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hov15 : 4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 := by
    cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
      Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
  have hne3 : (hiLoOf (pTup p)).hi ≠ 3 := hiLoOf_hi_ne_3_of_p4 (by omega)
  have hp0_ge : D / 2 ≤ p.2.2.2.2.2 := p0_ge_of_hi_ne_3 (by omega) hne3 hphi
  have hle : D / 2 ≤ (outCountsHL hl B C D).2.2.2.2.2 := hp0_ge
  rw [outCountsHL_p0 hv] at hle
  have hC_bound : C ≤ 2 ∧ C + 5 ≤ D := by
    cases hl <;> (
      simp only [validHBCD, countsHL, lowC, highC, HiLo.hi, Nat.reduceEqDiff, ite_false, ite_true] at hv hle
      simp only [le_max_iff] at hle
      rcases hle with h | h | h | h | h | h <;> omega)
  have hC2 : C ≤ 2 := hC_bound.1
  have hCD5 : C + 5 ≤ D := hC_bound.2
  have hv2 : validHBCD hl (B - 4) C (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl (B - 4) C (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl (B - 4) C (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) (by simp only [decide_eq_decide]; omega) rfl
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 4 ≤ c.2.1 ∧ 4 ≤ c.2.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have hov14 := hovs.1
  have hov44_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = p.2.2.2.2.2 :=
    ov44_eq_p0 hovs.2
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov44 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 := by omega
  have hdec : outCountsHL hl (B - 4) C (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_402 hv hv2 (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2 (le_trans (by decide : 2 ≤ 4) hov14) (le_trans (by decide : 2 ≤ 4) hov15) hov44
  refine ⟨B - 4, C, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  exact pres_402 rfl hc' hphi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 800000 in
private lemma rank_br3b {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hnotsmall : ¬ (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6))
    (hbr3 : D + 6 ≤ B) (hnot3a : ¬ (6 ≤ D ∧ C ≤ 5 ∧ 2 * D ≤ B + 5 ∧ B ≤ 2 * D + 5)) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hv2 : validHBCD hl (B - 1) C D := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl (B - 1) C D := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl (B - 1) C D = tagFn hl B C D := by
    apply tagFn_in_pres rfl (by simp only [decide_eq_decide]; omega) rfl
      (by unfold sgnN; split_ifs <;> omega) rfl rfl
  have hcs : 1 ≤ c.2.1 ∧ 1 ≤ c.2.2.2.2.1 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hov14 : 3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 := by
    cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
      Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
  have hdec : outCountsHL hl (B - 1) C D =
      (p.1, p.2.1, p.2.2.1 - 1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2) :=
    outCountsHL_dec_100 hv hv2 (by omega) hcs.1 hcs.2 (le_trans (by decide : 1 ≤ 3) hov14)
  refine ⟨B - 1, C, D, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  have hgap : (2 * p.2.2.2.2.2 + D % 2) + 2 ≤ p.2.2.2.1 + p.2.2.1 ∨
      (p.2.2.2.1 + p.2.2.1) + 3 ≤ 2 * p.2.2.2.2.2 + D % 2 := by
    by_cases hC6 : 6 ≤ C
    · left
      have hCD3 : D ≤ 3 ∨ D ≤ C + 3 := by
        by_cases hD4 : 4 ≤ D
        · right; have := phiHD_eq_trichotomy hv hD4 hphi; omega
        · left; omega
      have hlb : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤
          p.2.2.2.1 + p.2.2.1 := by omega
      have hdu : 2 * p.2.2.2.2.2 + D % 2 ≤ D + 2 := by
        by_cases hD2 : 2 ≤ D
        · have := hp0b.2.1 hD2; omega
        · have := outCountsHL_p0_le_one hv (by omega); change p.2.2.2.2.2 ≤ 1 at this; omega
      have h24 : (D + 2) + 2 ≤
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 := by
        by_cases hD5 : 5 ≤ D
        · have hoth : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
              ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
              ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
              ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
              ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0 := by
            cases hl <;> (
              simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
                Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
              exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
            ov33_eq_p0 hoth
          have hd3 : D / 2 - 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by
            have := hp0b.2.2 hD5; omega
          cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv hd3 ⊢; omega)
        · cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
      omega
    · by_cases hB2D : 2 * D + 6 ≤ B
      · left
        have hdu : 2 * p.2.2.2.2.2 + D % 2 ≤ D + 2 := by
          by_cases hD2 : 2 ≤ D
          · have := hp0b.2.1 hD2; omega
          · have := outCountsHL_p0_le_one hv (by omega); change p.2.2.2.2.2 ≤ 1 at this; omega
        have h14 : (D + 2) + 2 ≤
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 := by
          cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
        omega
      · right
        have hD12 : 12 ≤ D := by omega
        have htri := phiHD_eq_trichotomy hv (by omega) hphi
        have hC2 : C ≤ 2 := by omega
        have hzs : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 3 = 0 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 = 0 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 2 = 0 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 3 = 0 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 5 = 0 ∧
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
              ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 + 3 ≤ D := by
          cases hl <;> (
            simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
              Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
        have hov15 := hzs.1
        have hne3 : (hiLoOf (pTup p)).hi ≠ 3 := hiLoOf_hi_ne_3_of_p4 (by omega)
        have hp0_ge : D / 2 ≤ p.2.2.2.2.2 := p0_ge_of_hi_ne_3 (by omega) hne3 hphi
        have hpe : p = pairCounts c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m := rfl
        have hsum_u : p.2.2.2.1 + p.2.2.1 =
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 := by
          rw [hpe, pairCounts_eq_ovAt]; dsimp only; omega
        omega
  exact pres_100 rfl hc' hphi (by omega) (by omega) hgap

set_option maxHeartbeats 400000 in
private lemma rank_br4a {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hbr4 : D + 6 ≤ C) (hBhi : B ≤ D + 5) (hD6 : 6 ≤ D)
    (hlo : 2 * D ≤ B + C + 5) (hhi : B + C ≤ 2 * D + 5) (hBD3 : B + 3 ≤ D) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hv2 : validHBCD hl B (C - 4) (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl B (C - 4) (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl B (C - 4) (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) rfl (by omega)
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 4 ≤ c.2.2.1 ∧ 4 ≤ c.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 2 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ∧
      (3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∨
        1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5) ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩)
  have hov25 := hovs.1
  have hov23 := hovs.2.1
  have hov_or := hovs.2.2.1
  have hov23_15 := hovs.2.2.2.1
  have hov24_25 := hovs.2.2.2.2.1
  have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
    ov33_eq_p0 hovs.2.2.2.2.2
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov33 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by omega
  have hdec : outCountsHL hl B (C - 4) (D - 2) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1 - 2, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_042 hv hv2 (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2 (le_trans (by decide : 2 ≤ 3) hov23) hov25 hov33
  refine ⟨B, C - 4, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  exact pres_042 rfl hc' hphi (by omega)
    (hov_or.imp (fun h => by omega) (fun h => by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 400000 in
private lemma rank_br4b {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hbr4 : D + 6 ≤ C) (hBhi : B ≤ D + 5) (hD6 : 6 ≤ D)
    (hlo : 2 * D ≤ B + C + 5) (hhi : B + C ≤ 2 * D + 5) (hDB2 : D ≤ B + 2) :
    HasSmallerStep hl B C D := by
  by_cases h41 : hl = .h41 ∧ B = 4 ∧ D = 6
  · exfalso
    rcases h41 with ⟨rfl, rfl, rfl⟩
    have hC : C = 12 ∨ C = 13 := by omega
    rw [← inCoreB_eq_true] at hc'
    rcases hC with rfl | rfl <;> exact absurd (by decide) hc'
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hB4 : 4 ≤ B := by omega
  have hv2 : validHBCD hl (B - 2) (C - 2) (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl (B - 2) (C - 2) (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl (B - 2) (C - 2) (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) (by simp only [decide_eq_decide]; omega) (by omega)
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 2 ≤ c.2.1 ∧ 2 ≤ c.2.2.1 ∧ 2 ≤ c.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ∧
      3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true, reduceCtorEq, false_and, true_and] at hv h41 ⊢
      exact ⟨by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩)
  have hov15 := hovs.1
  have hov15_23 := hovs.2.1
  have hov24 := hovs.2.2.1
  have hov24_25 := hovs.2.2.2.1
  have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
    ov33_eq_p0 hovs.2.2.2.2
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov33 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by omega
  have hdec : outCountsHL hl (B - 2) (C - 2) (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1 - 2, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_222 hv hv2 (by omega) (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2
      (le_trans (by decide : 2 ≤ 3) hov15) (le_trans (by decide : 2 ≤ 3) hov24) hov33
  refine ⟨B - 2, C - 2, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  exact pres_222 rfl hc' hphi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 400000 in
private lemma rank_br4c {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hnotsmall : ¬ (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6))
    (hbr4 : D + 6 ≤ C) (hBhi : B ≤ D + 5)
    (hnot4ab : ¬ (6 ≤ D ∧ 2 * D ≤ B + C + 5 ∧ B + C ≤ 2 * D + 5)) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hv2 : validHBCD hl B (C - 1) D := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl B (C - 1) D := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl B (C - 1) D = tagFn hl B C D := by
    apply tagFn_in_pres rfl rfl (by omega) rfl
      (by unfold sgnN; split_ifs <;> omega) (by simp only [decide_eq_decide]; omega)
  have hcs : 1 ≤ c.2.2.1 ∧ 1 ≤ c.2.2.2.1 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hov23 : 3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 := by
    cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
      Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
  have hdec : outCountsHL hl B (C - 1) D =
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1 - 1, p.2.2.2.2.2) :=
    outCountsHL_dec_010 hv hv2 (by omega) hcs.1 hcs.2 (le_trans (by decide : 1 ≤ 3) hov23)
  refine ⟨B, C - 1, D, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  have hgap : (2 * p.2.2.2.2.2 + D % 2) + 2 ≤ p.2.2.2.2.1 + p.2.1 ∨
      (p.2.2.2.2.1 + p.2.1) + 1 ≤ 2 * p.2.2.2.2.2 + D % 2 := by
    by_cases hBCbig : 2 * D + 6 ≤ B + C
    · left
      have hdu : 2 * p.2.2.2.2.2 + D % 2 ≤ D + 2 := by
        by_cases hD2 : 2 ≤ D
        · have := hp0b.2.1 hD2; omega
        · have := outCountsHL_p0_le_one hv (by omega); change p.2.2.2.2.2 ≤ 1 at this; omega
      have hlb : (D + 2) + 2 ≤
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 +
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 := by
        cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
          Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢; omega)
      omega
    · right
      have hD12 : 12 ≤ D := by omega
      have hzs : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 4 = 0 ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 1 = 0 ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 2 = 0 ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 4 = 0 ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 5 = 0 ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 +
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 + 1 ≤ D ∧
          ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 + 1 ≤ D - 2 := by
        cases hl <;> (
          simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      have hpe : p = pairCounts c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m := rfl
      by_cases hp4 : 1 ≤ p.1 + p.2.1
      · have hne3 : (hiLoOf (pTup p)).hi ≠ 3 := hiLoOf_hi_ne_3_of_p4 hp4
        have hp0_ge : D / 2 ≤ p.2.2.2.2.2 := p0_ge_of_hi_ne_3 (by omega) hne3 hphi
        have hsum_u : p.2.2.2.2.1 + p.2.1 =
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 +
            ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 := by
          rw [hpe, pairCounts_eq_ovAt]; dsimp only; omega
        omega
      · have hp0_ge : D / 2 - 1 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
        have hp21 : p.2.1 = 0 := by omega
        have hp1_eq : p.2.2.2.2.1 = ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 := by
          rw [hpe, pairCounts_eq_ovAt]; dsimp only; omega
        omega
  exact pres_010 rfl hc' hphi (by omega) (by omega) hgap

set_option maxHeartbeats 400000 in
private lemma rank_br5 {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hD11 : 11 ≤ D) (hBhi : B ≤ D + 5) (hC5 : C ≤ 5) (hDle : D ≤ B + C + 4) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have htri := phiHD_eq_trichotomy hv (by omega) hphi
  have hC2 : C ≤ 2 := by omega
  have hB8 : 8 ≤ B := by omega
  have hv2 : validHBCD hl (B - 2) C (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl (B - 2) C (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl (B - 2) C (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) (by simp only [decide_eq_decide]; omega) rfl
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 2 ≤ c.2.1 ∧ 2 ≤ c.2.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 3 = 0 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 2 = 0 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 3 = 0 := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega⟩,
        by omega, by omega, by omega⟩)
  have hov15 := hovs.1
  have hov44_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = p.2.2.2.2.2 :=
    ov44_eq_p0 hovs.2.1
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov44 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 := by omega
  have hdec : outCountsHL hl (B - 2) C (D - 2) =
      (p.1, p.2.1 - 2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_202 hv hv2 (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2 (le_trans (by decide : 2 ≤ 4) hov15) hov44
  refine ⟨B - 2, C, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  have hCu5 : p.2.2.2.1 + p.2.2.1 + 5 ≤ 2 * p.2.2.2.2.2 + D % 2 := by
    have hne3 : (hiLoOf (pTup p)).hi ≠ 3 := hiLoOf_hi_ne_3_of_p4 (by omega)
    have hp0_ge : D / 2 ≤ p.2.2.2.2.2 := p0_ge_of_hi_ne_3 (by omega) hne3 hphi
    have hp0_le_d4 : p.2.2.2.2.2 ≤
        m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 4)
                (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1) := by
      rw [← hov44_eq]; dsimp only [ovAt]; rw [ovI_eq]; simp only [Nat.reduceSub, Nat.reduceAdd]; omega
    have h14_le : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 ≤
        lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
        highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1 := by
      dsimp only [ovAt]; rw [ovI_eq]; simp only [Nat.reduceSub, Nat.reduceAdd]; omega
    have h25_24_le := ovAt_add_adj_le c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
    have h35_le : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 5 ≤ c.2.2.2.1 := by
      simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hlin : (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
        highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1) +
        c.2.2.1 + c.2.2.2.1 + 5 ≤ 2 * p.2.2.2.2.2 + D % 2 := by
      have hd4 : D / 2 ≤
          m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 4)
                  (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1) := by omega
      have hlin' : (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
          highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 1) +
          c.2.2.1 + c.2.2.2.1 + 5 ≤ 2 * (D / 2) + D % 2 := by
        cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
          Nat.reduceEqDiff, ite_false, ite_true] at hv hd4 ⊢; omega)
      omega
    have hpe : p = pairCounts c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m := rfl
    have hsum_u : p.2.2.2.1 + p.2.2.1 =
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 5 := by
      rw [hpe, pairCounts_eq_ovAt]; dsimp only; omega
    omega
  exact pres_202 rfl hphi (by omega) (by omega) (by omega) (by omega) hCu5

set_option maxHeartbeats 400000 in
private lemma rank_br6a {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hB6 : B ≤ 6) (hC8 : 8 ≤ C) (hChi : C ≤ D + 5) (hD11 : 11 ≤ D) (hDC3 : D ≤ C + 3)
    (hov23 : 3 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 3)
    (hBC2D : 2 * D ≤ B + C + 4) (hCD3 : D + 3 ≤ C) : HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  change 3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 at hov23
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hv2 : validHBCD hl B (C - 4) (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl B (C - 4) (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl B (C - 4) (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) rfl (by omega)
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 4 ≤ c.2.2.1 ∧ 4 ≤ c.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ∧
      4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have hov25 := hovs.1
  have hov23_15 := hovs.2.1
  have hov24_25 := hovs.2.2.1
  have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
    ov33_eq_p0 hovs.2.2.2
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov33 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by omega
  have hdec : outCountsHL hl B (C - 4) (D - 2) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1 - 2, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_042 hv hv2 (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2 (le_trans (by decide : 2 ≤ 3) hov23) (le_trans (by decide : 2 ≤ 3) hov25) hov33
  refine ⟨B, C - 4, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  exact pres_042 rfl hc' hphi (by omega) (Or.inl (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega)

set_option maxHeartbeats 800000 in
private lemma rank_br6b {hl : HiLo} {B C D : ℕ} (hv : validHBCD hl B C D) (hc : ¬ inCore hl B C D)
    (hc' : ¬ inCore (hiLoOf (pTup (outCountsHL hl B C D))) (pB (outCountsHL hl B C D))
      (pC (outCountsHL hl B C D)) (pD (outCountsHL hl B C D) D))
    (hphi : phiHD (hiLoOf (pTup (outCountsHL hl B C D))) (pD (outCountsHL hl B C D) D) = phiHD hl D)
    (hB6 : B ≤ 6) (hC8 : 8 ≤ C) (hChi : C ≤ D + 5) (hD11 : 11 ≤ D) (hDC3 : D ≤ C + 3)
    (hnot52 : ¬ (hl = .h52 ∧ 5 ≤ B ∧ D ≤ C))
    (hnot6a : ¬ (3 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1 (countsHL hl B C D).2.2.1
      (countsHL hl B C D).2.2.2.1 (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 3 ∧ 2 * D ≤ B + C + 4 ∧ D + 3 ≤ C)) :
    HasSmallerStep hl B C D := by
  dsimp only [HasSmallerStep]
  set c := countsHL hl B C D
  set A := if hl.hi = 5 then 1 else 0
  set m := (2 * (A + B + C) + D) / 2
  set p := outCountsHL hl B C D
  change ¬ (3 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ∧ 2 * D ≤ B + C + 4 ∧ D + 3 ≤ C) at hnot6a
  have hge : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ p.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 4 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ≤ p.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 4 ≤ p.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ p.2.2.2.2.1 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 ≤ p.2.2.2.2.2 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 ≤ p.2.2.2.2.2 :=
    out_ge_ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m
  have hp0b : (D ≤ 1 → p.2.2.2.2.2 ≤ 2) ∧ (2 ≤ D → p.2.2.2.2.2 ≤ D / 2 + 1) ∧
      (5 ≤ D → D / 2 ≤ p.2.2.2.2.2 + 1) := p0_bounds_of_phiHD_eq hphi
  have hv2 : validHBCD hl B (C - 2) (D - 2) := by
    cases hl <;> simp [validHBCD, HiLo.hi] at hv ⊢ <;> omega
  have hc2 : ¬ inCore hl B (C - 2) (D - 2) := by
    cases hl <;> (simp only [inCore, reduceCtorEq, false_and, true_and, or_false, false_or] at hc ⊢; first | exact not_false | omega)
  have htin : tagFn hl B (C - 2) (D - 2) = tagFn hl B C D := by
    apply tagFn_in_pres (by omega) rfl (by omega)
      (by unfold sgnN; split_ifs <;> omega) (by unfold sgnN; split_ifs <;> omega)
      (by simp only [decide_eq_decide]; omega)
  have hcs : 2 ≤ c.2.2.1 ∧ 2 ≤ c.2.2.2.1 ∧ 2 ≤ c.2.2.2.2.2 := by
    cases hl <;> simp [c, countsHL, validHBCD] at hv ⊢ <;> omega
  have hovs : 4 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 5 ∧
      (ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 0 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 1 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 2 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 4 = 0 ∧
       ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 5 5 = 0) ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 4 = 0 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 0 1 = 0 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 2 = 0 ∧
      ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 4 5 = 0 := by
    cases hl <;> (
      simp only [c, countsHL, m, A, HiLo.hi, ovAt, ovI_eq, lowC, highC, validHBCD,
        Nat.reduceEqDiff, ite_false, ite_true] at hv ⊢
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega⟩,
        by omega, by omega, by omega, by omega⟩)
  have hov25 := hovs.1
  have hov33_eq : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 = p.2.2.2.2.2 :=
    ov33_eq_p0 hovs.2.1
  have hp0_ge2 : 2 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
  have hov33 : 1 ≤ ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 3 := by omega
  have hdec : outCountsHL hl B (C - 2) (D - 2) =
      (p.1, p.2.1, p.2.2.1 - 2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 - 1) :=
    outCountsHL_dec_022 hv hv2 (by omega) (by omega)
      hcs.1 hcs.2.1 hcs.2.2 (le_trans (by decide : 2 ≤ 4) hov25) hov33
  refine ⟨B, C - 2, D - 2, by omega, hv2, hc2, htin, ?_⟩
  rw [hdec]
  have hBu3 : p.2.2.2.2.1 + p.2.1 + 3 ≤ 2 * p.2.2.2.2.2 + D % 2 := by
    have hp0_le_d3 : p.2.2.2.2.2 ≤
        m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3)
                (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2) := by
      rw [← hov33_eq]; dsimp only [ovAt]; rw [ovI_eq]; simp only [Nat.reduceSub, Nat.reduceAdd]; omega
    have h15_le : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 ≤ c.2.1 := by
      simp only [ovAt, ovI_eq, lowC, highC]; omega
    have h23_le : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤
        lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3 -
        highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 := by
      dsimp only [ovAt]; rw [ovI_eq]; simp only [Nat.reduceSub, Nat.reduceAdd]; omega
    have h34_le : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 4 ≤
        highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
        lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3 := by
      dsimp only [ovAt]; rw [ovI_eq]; simp only [Nat.reduceSub, Nat.reduceAdd]; omega
    have hpe : p = pairCounts c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m := rfl
    have hsum_u : p.2.2.2.2.1 + p.2.1 =
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 +
        ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 4 := by
      rw [hpe, pairCounts_eq_ovAt]; dsimp only; omega
    by_cases hp4 : 1 ≤ p.1 + p.2.1
    · have hne3 : (hiLoOf (pTup p)).hi ≠ 3 := hiLoOf_hi_ne_3_of_p4 hp4
      have hp0_ge : D / 2 ≤ p.2.2.2.2.2 := p0_ge_of_hi_ne_3 (by omega) hne3 hphi
      have hd3 : D / 2 ≤
          m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3)
                  (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2) := by omega
      by_cases hHL : highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 ≤
          lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3
      · have hz34 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 4 = 0 := by omega
        by_cases hov2 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ 2
        · have hlin : c.2.1 + 2 + 3 ≤ 2 * (D / 2) + D % 2 := by
            cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
              Nat.reduceEqDiff, ite_false, ite_true, reduceCtorEq, false_and, true_and] at hv hd3 hHL hnot52 ⊢; omega)
          omega
        · have hBC : B + C + 5 ≤ 2 * D ∨ C ≤ D + 2 := by omega
          have hlin : c.2.1 + (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3 -
              highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2) + 3 ≤
              2 * (D / 2) + D % 2 := by
            rcases hBC with hBC | hC2 <;>
              cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
                Nat.reduceEqDiff, ite_false, ite_true, reduceCtorEq, false_and, true_and] at hv hd3 hHL hnot52 ⊢; omega)
          omega
      · have hz23 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 = 0 := by omega
        have hlin : c.2.1 + (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
            lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3) + 3 ≤
            2 * (D / 2) + D % 2 := by
          cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv hd3 hHL ⊢; omega)
        omega
    · have hp0_ge : D / 2 - 1 ≤ p.2.2.2.2.2 := by have := hp0b.2.2 (by omega); omega
      have hd3 : D / 2 - 1 ≤
          m - max (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3)
                  (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2) := by omega
      have hp21 : p.2.1 = 0 := by omega
      have hz15 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 1 5 = 0 := by omega
      by_cases hHL : highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 ≤
          lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3
      · have hz34 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 3 4 = 0 := by omega
        by_cases hov2 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 ≤ 2
        · omega
        · have hBC : B + C + 5 ≤ 2 * D ∨ C ≤ D + 2 := by omega
          have hlin : (lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3 -
              highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2) + 3 ≤
              2 * (D / 2 - 1) + D % 2 := by
            rcases hBC with hBC | hC2 <;>
              cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
                Nat.reduceEqDiff, ite_false, ite_true] at hv hd3 hHL ⊢; omega)
          omega
      · have hz23 : ovAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 m 2 3 = 0 := by omega
        have hlin : (highC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 2 -
            lowC c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 3) + 3 ≤
            2 * (D / 2 - 1) + D % 2 := by
          cases hl <;> (simp only [c, countsHL, m, A, HiLo.hi, lowC, highC, validHBCD,
            Nat.reduceEqDiff, ite_false, ite_true] at hv hd3 hHL ⊢; omega)
        omega
  exact pres_022 rfl hc' hphi (by omega) (by omega) (by omega) (by omega) hBu3

private lemma rank_lt_of_phi_eq (hl : HiLo) :
    ∀ (B C D : ℕ), validHBCD hl B C D → ¬ inCore hl B C D →
    let p := outCountsHL hl B C D
    let hlu := hiLoOf (pTup p)
    let Bu := pB p; let Cu := pC p; let Du := pD p D
    ¬ inCore hlu Bu Cu Du → phiHD hlu Du = phiHD hl D →
    rankTag (tagFn hlu Bu Cu Du) < rankTag (tagFn hl B C D) := by
  intro B C D
  induction hS : B + C + D using Nat.strong_induction_on generalizing B C D with
  | h S ih =>
    dsimp only
    intro hv hc hc' hphi
    by_cases hsmall : D < 11 ∧ ((B < D + 6 ∧ C < D + 6 ∧ ¬ (6 ≤ D ∧ 7 ≤ B ∧ 6 ≤ C)) ∨
        (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6))
    · exact rank_lt_of_small hsmall.1 hsmall.2 hv hc hc' hphi
    · have hstep : HasSmallerStep hl B C D := by
        have hnotsmall6 : ¬ (D < 6 ∧ B < 2 * D + 6 ∧ C < 2 * D + 6) := fun h => hsmall ⟨by omega, Or.inr h⟩
        by_cases hbr1 : B + C + 5 ≤ D ∧ 11 ≤ D
        · exact rank_br1 hv hc hphi hbr1.1 hbr1.2
        · by_cases hbr2 : (7 ≤ B ∨ (hl = .h52 ∧ 5 ≤ B ∧ D ≤ C)) ∧ 6 ≤ C ∧ 6 ≤ D ∧ B ≤ D + 6 ∧ C ≤ D + 6
          · exact rank_br2 hv hc hc' hphi hbr2.1 hbr2.2.1 hbr2.2.2.1 hbr2.2.2.2.1 hbr2.2.2.2.2
          · by_cases hbr3 : D + 6 ≤ B
            · by_cases hbr3a : 6 ≤ D ∧ C ≤ 5 ∧ 2 * D ≤ B + 5 ∧ B ≤ 2 * D + 5
              · exact rank_br3a hv hc hc' hphi hbr3 hbr3a.1 hbr3a.2.1 hbr3a.2.2.1 hbr3a.2.2.2
              · exact rank_br3b hv hc hc' hphi hnotsmall6 hbr3 hbr3a
            · by_cases hbr4 : D + 6 ≤ C
              · by_cases hbr4ab : 6 ≤ D ∧ 2 * D ≤ B + C + 5 ∧ B + C ≤ 2 * D + 5
                · by_cases h4a : B + 3 ≤ D
                  · exact rank_br4a hv hc hc' hphi hbr4 (by omega) hbr4ab.1 hbr4ab.2.1 hbr4ab.2.2 h4a
                  · exact rank_br4b hv hc hc' hphi hbr4 (by omega) hbr4ab.1 hbr4ab.2.1 hbr4ab.2.2 (by omega)
                · exact rank_br4c hv hc hc' hphi hnotsmall6 hbr4 (by omega) hbr4ab
              · by_cases hC5 : C ≤ 5
                · exact rank_br5 hv hc hphi (by omega) (by omega) hC5 (by omega)
                · have hD11 : 11 ≤ D := by omega
                  have htri := phiHD_eq_trichotomy hv (by omega) hphi
                  have hnot52 : ¬ (hl = .h52 ∧ 5 ≤ B ∧ D ≤ C) :=
                    fun h => hbr2 ⟨Or.inr h, by omega, by omega, by omega, by omega⟩
                  by_cases h6a : 3 ≤ ovAt (countsHL hl B C D).1 (countsHL hl B C D).2.1
                      (countsHL hl B C D).2.2.1 (countsHL hl B C D).2.2.2.1
                      (countsHL hl B C D).2.2.2.2.1 (countsHL hl B C D).2.2.2.2.2
                      ((2 * ((if hl.hi = 5 then 1 else 0) + B + C) + D) / 2) 2 3 ∧
                      2 * D ≤ B + C + 4 ∧ D + 3 ≤ C
                  · exact rank_br6a hv hc hc' hphi (by omega) (by omega) (by omega) hD11 (by omega) h6a.1 h6a.2.1 h6a.2.2
                  · exact rank_br6b hv hc hc' hphi (by omega) (by omega) (by omega) hD11 (by omega) hnot52 h6a
      rcases hstep with ⟨B2, C2, D2, hlt, hv2, hc2, htin, hc2', hphi2, htout⟩
      have hr := ih (B2 + C2 + D2) (by omega) B2 C2 D2 rfl hv2 hc2 hc2' hphi2
      rw [← htout, ← htin]
      exact hr

private lemma tupSum_eq (t : Tup) :
    tupSum t = t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 := by
  rcases t with ⟨_, _, _, _, _⟩; rfl

private lemma tup_of_ovAt {c0 c1 c2 c3 c4 c5 m a05 a04 a15 a03 a14 a25 a02 a13 a24 a35 a01 a12 a23 a34 a45 : ℕ}
    (h05 : ovAt c0 c1 c2 c3 c4 c5 m 0 5 = a05) (h04 : ovAt c0 c1 c2 c3 c4 c5 m 0 4 = a04)
    (h15 : ovAt c0 c1 c2 c3 c4 c5 m 1 5 = a15) (h03 : ovAt c0 c1 c2 c3 c4 c5 m 0 3 = a03)
    (h14 : ovAt c0 c1 c2 c3 c4 c5 m 1 4 = a14) (h25 : ovAt c0 c1 c2 c3 c4 c5 m 2 5 = a25)
    (h02 : ovAt c0 c1 c2 c3 c4 c5 m 0 2 = a02) (h13 : ovAt c0 c1 c2 c3 c4 c5 m 1 3 = a13)
    (h24 : ovAt c0 c1 c2 c3 c4 c5 m 2 4 = a24) (h35 : ovAt c0 c1 c2 c3 c4 c5 m 3 5 = a35)
    (h01 : ovAt c0 c1 c2 c3 c4 c5 m 0 1 = a01) (h12 : ovAt c0 c1 c2 c3 c4 c5 m 1 2 = a12)
    (h23 : ovAt c0 c1 c2 c3 c4 c5 m 2 3 = a23) (h34 : ovAt c0 c1 c2 c3 c4 c5 m 3 4 = a34)
    (h45 : ovAt c0 c1 c2 c3 c4 c5 m 4 5 = a45) :
    let p := pairCounts c0 c1 c2 c3 c4 c5 m
    (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1) =
      (a05, a04 + a15, a03 + a14 + a25, a02 + a13 + a24 + a35, a01 + a12 + a23 + a34 + a45) := by
  simp only [pairCounts_eq_ovAt, h05, h04, h15, h03, h14, h25, h02, h13, h24, h35, h01, h12, h23, h34, h45]

private def IsTupCyc (n : ℕ) (t : Tup) : Prop :=
  validTup n t ∧ ∃ p, 1 ≤ p ∧ (nextT n)^[p] t = t ∧ ∀ j < p, validTup n ((nextT n)^[j] t)

private lemma isTupCyc_next {n : ℕ} {t : Tup} (h : IsTupCyc n t) :
    IsTupCyc n (nextT n t) := by
  rcases h with ⟨hv, p, hp, hcyc, hall⟩
  have h1 : validTup n (nextT n t) := by
    by_cases hp1 : p = 1
    · subst hp1; simp only [Function.iterate_one] at hcyc; rw [hcyc]; exact hv
    · exact hall 1 (by omega)
  refine ⟨h1, p, hp, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hcyc]
  · intro j hj
    rw [← Function.iterate_succ_apply]
    change validTup n ((nextT n)^[j + 1] t)
    by_cases hjp : j + 1 = p
    · rw [hjp, hcyc]; exact hv
    · exact hall (j + 1) (by omega)

private lemma isTupCyc_iter {n : ℕ} {t : Tup} (h : IsTupCyc n t) (j : ℕ) :
    IsTupCyc n ((nextT n)^[j] t) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact isTupCyc_next ih

private def KnownCyc (n : ℕ) (t : Tup) : Prop :=
  let (t5, t4, t3, t2, t1) := t
  let k := tupSum t
  let D := n - 2 * k
  (2 * k ≤ n ∧ 1 ≤ t5 ∧ 1 ≤ t3 ∧ 1 ≤ t1 ∧ t4 = D ∧ t2 = D) ∨
  (n % 2 = 0 ∧ 2 * k = n ∧ t5 = 0 ∧ 1 ≤ t1 ∧ t4 = 1 ∧ t2 = 1) ∨
  (t5 = 0 ∧ t1 = 0 ∧ t4 = t2 ∧ 5 * t4 + 3 * t3 = n ∧ 1 ≤ t4 + t3) ∨
  (n % 2 = 1 ∧ 9 ≤ n ∧ (t = (0, 2, 0, 0, n / 2 - 2) ∨ t = (1, 0, n / 2 - 2, 1, 0)))

private lemma nextT_F1 {n t5 D t3 t1 : ℕ} (h5 : 1 ≤ t5) (h3 : 1 ≤ t3) (h1 : 1 ≤ t1)
    (hn : 2 * (t5 + D + t3 + D + t1) + D = n) :
    nextT n (t5, D, t3, D, t1) = (t5, D, t1, D, t3) := by
  have hhi : hiOf (t5, D, t3, D, t1) = 5 := by unfold hiOf; dsimp only; split_ifs <;> omega
  have hlo : loOf (t5, D, t3, D, t1) = 1 := by unfold loOf; dsimp only; split_ifs <;> omega
  have hc : fastCount n (t5, D, t3, D, t1) 0 = t5 ∧
      fastCount n (t5, D, t3, D, t1) 1 = t1 + D ∧
      fastCount n (t5, D, t3, D, t1) 2 = D + t3 ∧
      fastCount n (t5, D, t3, D, t1) 3 = D + t3 ∧
      fastCount n (t5, D, t3, D, t1) 4 = t1 + D ∧
      fastCount n (t5, D, t3, D, t1) 5 = D + t5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  unfold nextT
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have hm : n / 2 = t5 + D + t3 + D + t1 + D / 2 := by omega
  rw [hm]
  have h := tup_of_ovAt (c0 := t5) (c1 := t1 + D) (c2 := D + t3) (c3 := D + t3) (c4 := t1 + D)
    (c5 := D + t5) (m := t5 + D + t3 + D + t1 + D / 2)
    (a05 := t5) (a04 := 0) (a15 := D) (a03 := 0) (a14 := t1) (a25 := 0)
    (a02 := 0) (a13 := 0) (a24 := D) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := t3) (a34 := 0) (a45 := 0)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
  simpa using h

private lemma nextT_F2 {n t3 t1 : ℕ} (h1 : 1 ≤ t1) (hn : 2 * (1 + t3 + 1 + t1) = n) :
    nextT n (0, 1, t3, 1, t1) = (0, 1, t1 - 1, 1, t3 + 1) := by
  have hhi : hiOf (0, 1, t3, 1, t1) = 4 := by unfold hiOf; dsimp only; split_ifs <;> omega
  have hlo : loOf (0, 1, t3, 1, t1) = 1 := by unfold loOf; dsimp only; split_ifs <;> omega
  have hc : fastCount n (0, 1, t3, 1, t1) 0 = 1 ∧
      fastCount n (0, 1, t3, 1, t1) 1 = t1 - 1 ∧
      fastCount n (0, 1, t3, 1, t1) 2 = t3 + 2 ∧
      fastCount n (0, 1, t3, 1, t1) 3 = t3 + 1 ∧
      fastCount n (0, 1, t3, 1, t1) 4 = t1 + 1 ∧
      fastCount n (0, 1, t3, 1, t1) 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  unfold nextT
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have hm : n / 2 = t3 + t1 + 2 := by omega
  rw [hm]
  have h := tup_of_ovAt (c0 := 1) (c1 := t1 - 1) (c2 := t3 + 2) (c3 := t3 + 1) (c4 := t1 + 1)
    (c5 := 0) (m := t3 + t1 + 2)
    (a05 := 0) (a04 := 1) (a15 := 0) (a03 := 0) (a14 := t1 - 1) (a25 := 0)
    (a02 := 0) (a13 := 0) (a24 := 1) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := t3 + 1) (a34 := 0) (a45 := 0)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
  simpa using h

private lemma nextT_F3 {n a b : ℕ} (hab : 1 ≤ a + b) (hn : 5 * a + 3 * b = n) :
    nextT n (0, a, b, a, 0) = (0, a, b, a, 0) := by
  have hc : fastCount n (0, a, b, a, 0) 0 = 0 ∧
      fastCount n (0, a, b, a, 0) 1 = a ∧
      fastCount n (0, a, b, a, 0) 2 = a + b ∧
      fastCount n (0, a, b, a, 0) 3 = a + b ∧
      fastCount n (0, a, b, a, 0) 4 = a ∧
      fastCount n (0, a, b, a, 0) 5 = a + b := by
    by_cases ha : 1 ≤ a
    · have hhi : hiOf (0, a, b, a, 0) = 4 := by unfold hiOf; dsimp only; split_ifs <;> omega
      have hlo : loOf (0, a, b, a, 0) = 2 := by unfold loOf; dsimp only; split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
    · have ha0 : a = 0 := by omega
      subst ha0
      have hhi : hiOf (0, 0, b, 0, 0) = 3 := by unfold hiOf; dsimp only; split_ifs <;> omega
      have hlo : loOf (0, 0, b, 0, 0) = 3 := by unfold loOf; dsimp only; split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  unfold nextT
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have hm : n / 2 = 2 * a + b + (a + b) / 2 := by omega
  rw [hm]
  have h := tup_of_ovAt (c0 := 0) (c1 := a) (c2 := a + b) (c3 := a + b) (c4 := a)
    (c5 := a + b) (m := 2 * a + b + (a + b) / 2)
    (a05 := 0) (a04 := 0) (a15 := a) (a03 := 0) (a14 := 0) (a25 := b)
    (a02 := 0) (a13 := 0) (a24 := a) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := 0) (a34 := 0) (a45 := 0)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
  simpa using h

private lemma nextT_F4a {n : ℕ} (hodd : n % 2 = 1) (hn : 9 ≤ n) :
    nextT n (0, 2, 0, 0, n / 2 - 2) = (1, 0, n / 2 - 2, 1, 0) := by
  have hhi : hiOf (0, 2, 0, 0, n / 2 - 2) = 4 := by unfold hiOf; dsimp only; split_ifs <;> omega
  have hlo : loOf (0, 2, 0, 0, n / 2 - 2) = 1 := by unfold loOf; dsimp only; split_ifs <;> omega
  have hc : fastCount n (0, 2, 0, 0, n / 2 - 2) 0 = 1 ∧
      fastCount n (0, 2, 0, 0, n / 2 - 2) 1 = n / 2 - 2 ∧
      fastCount n (0, 2, 0, 0, n / 2 - 2) 2 = 1 ∧
      fastCount n (0, 2, 0, 0, n / 2 - 2) 3 = 0 ∧
      fastCount n (0, 2, 0, 0, n / 2 - 2) 4 = n / 2 ∧
      fastCount n (0, 2, 0, 0, n / 2 - 2) 5 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  unfold nextT
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have h := tup_of_ovAt (c0 := 1) (c1 := n / 2 - 2) (c2 := 1) (c3 := 0) (c4 := n / 2)
    (c5 := 1) (m := n / 2)
    (a05 := 1) (a04 := 0) (a15 := 0) (a03 := 0) (a14 := n / 2 - 2) (a25 := 0)
    (a02 := 0) (a13 := 0) (a24 := 1) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := 0) (a34 := 0) (a45 := 0)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
  simpa using h

private lemma nextT_F4b {n : ℕ} (hodd : n % 2 = 1) (hn : 9 ≤ n) :
    nextT n (1, 0, n / 2 - 2, 1, 0) = (0, 2, 0, 0, n / 2 - 2) := by
  have hhi : hiOf (1, 0, n / 2 - 2, 1, 0) = 5 := by unfold hiOf; dsimp only; split_ifs <;> omega
  have hlo : loOf (1, 0, n / 2 - 2, 1, 0) = 2 := by unfold loOf; dsimp only; split_ifs <;> omega
  have hc : fastCount n (1, 0, n / 2 - 2, 1, 0) 0 = 0 ∧
      fastCount n (1, 0, n / 2 - 2, 1, 0) 1 = 2 ∧
      fastCount n (1, 0, n / 2 - 2, 1, 0) 2 = n / 2 - 2 ∧
      fastCount n (1, 0, n / 2 - 2, 1, 0) 3 = n / 2 - 1 ∧
      fastCount n (1, 0, n / 2 - 2, 1, 0) 4 = 0 ∧
      fastCount n (1, 0, n / 2 - 2, 1, 0) 5 = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  unfold nextT
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have h := tup_of_ovAt (c0 := 0) (c1 := 2) (c2 := n / 2 - 2) (c3 := n / 2 - 1) (c4 := 0)
    (c5 := 2) (m := n / 2)
    (a05 := 0) (a04 := 0) (a15 := 2) (a03 := 0) (a14 := 0) (a25 := 0)
    (a02 := 0) (a13 := 0) (a24 := 0) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := n / 2 - 2) (a34 := 0) (a45 := 0)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
  simpa using h

private lemma knownCyc_valid {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hk : KnownCyc n t) :
    validTup n t := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  rcases hk with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5⟩ | ⟨hodd, _, h4⟩
  · unfold validTup tupSum at *; dsimp only at *; omega
  · unfold validTup tupSum at *; dsimp only at *; omega
  · unfold validTup tupSum at *; dsimp only at *; omega
  · rcases h4 with h | h <;> (simp only [Prod.mk.injEq] at h; unfold validTup tupSum; dsimp only; omega)

private lemma knownCyc_next_and_inv {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hk : KnownCyc n t) :
    KnownCyc n (nextT n t) ∧ nextT n (nextT n t) = t := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  rcases hk with ⟨h2k, h5, h3, h1, ht4, ht2⟩ | ⟨hev, h2k, h5, h1, ht4, ht2⟩ |
      ⟨h5, h1, h42, h53, hpos⟩ | ⟨hodd, _, h4⟩
  · set D := n - 2 * tupSum (t5, t4, t3, t2, t1)
    have hD : 2 * (t5 + D + t3 + D + t1) + D = n := by
      simp only [D, tupSum] at h2k ht4 ht2 ⊢; omega
    rw [ht4, ht2]
    have hstep1 := nextT_F1 h5 h3 h1 hD
    have hstep2 := nextT_F1 (n := n) (D := D) h5 h1 h3 (by omega)
    rw [hstep1, hstep2]
    refine ⟨Or.inl ?_, rfl⟩
    dsimp only [tupSum] at *; omega
  · subst h5; subst ht4; subst ht2
    have h2 : 2 * (1 + t3 + 1 + t1) = n := by simpa [tupSum] using h2k
    have hstep1 := nextT_F2 h1 h2
    have hstep2 := nextT_F2 (n := n) (t3 := t1 - 1) (t1 := t3 + 1) (by omega) (by omega)
    rw [hstep1, hstep2]
    have hback : (0, 1, t3 + 1 - 1, 1, t1 - 1 + 1) = (0, 1, t3, 1, t1) := by
      simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega⟩
    rw [hback]
    refine ⟨Or.inr (Or.inl ?_), rfl⟩
    dsimp only [tupSum] at *; omega
  · subst h5; subst h1; subst h42
    have hstep := nextT_F3 hpos h53
    rw [hstep, hstep]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h53, hpos⟩)), rfl⟩
  · rcases h4 with h | h
    · rw [h, nextT_F4a hodd hn, nextT_F4b hodd hn]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨hodd, hn, Or.inr rfl⟩)), rfl⟩
    · rw [h, nextT_F4b hodd hn, nextT_F4a hodd hn]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨hodd, hn, Or.inl rfl⟩)), rfl⟩

private lemma knownCyc_isTupCyc {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hk : KnownCyc n t) :
    IsTupCyc n t := by
  have ⟨h1, h2⟩ := knownCyc_next_and_inv hn hk
  refine ⟨knownCyc_valid hn hk, 2, by omega, by simpa [Function.iterate_succ_apply] using h2, ?_⟩
  intro j hj
  rcases j with _ | _ | _
  · exact knownCyc_valid hn hk
  · exact knownCyc_valid hn h1
  · omega

private lemma hiLoOf_hi_eq_five_ite {t : Tup} (hk : 1 ≤ tupSum t) (ht5 : t.1 ≤ 1) :
    (if (hiLoOf t).hi = 5 then 1 else 0) = t.1 := by
  rw [(hiLoOf_hi_lo hk).1]
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  unfold hiOf; dsimp only at *; split_ifs <;> omega

private lemma inCore_implies_knownCyc {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hv : validTup n t)
    (ht5 : t.1 ≤ 1)
    (hcore : inCore (hiLoOf t) (t.2.2.2.2 + t.2.1) (t.2.2.2.1 + t.2.2.1) (n - 2 * tupSum t)) :
    KnownCyc n (nextT n t) := by
  set B := t.2.2.2.2 + t.2.1
  set C := t.2.2.2.1 + t.2.2.1
  set D := n - 2 * tupSum t
  have hvH := validHBCD_of_tup hn hv ht5
  have hce := countsHL_eq_fastCount hv ht5
  have hnext : nextT n t = pTup (outCountsHL (hiLoOf t) B C D) := by
    have hA := hiLoOf_hi_eq_five_ite hv.1 ht5
    have h2 : 2 * ((if (hiLoOf t).hi = 5 then 1 else 0) + B + C) + D = n := by
      rw [hA]; dsimp only [B, C, D]; have := hv.2.1; rw [tupSum_eq] at this ⊢; omega
    dsimp only [nextT, outCountsHL, pTup]
    rw [h2, hce]
  rw [hnext]
  rcases hcore with ⟨hhl, hDB, hDC⟩ | ⟨hhl, hD0, hC1⟩ | ⟨hhl, hCD, hB1, hBD⟩ |
      ⟨hhl, hCD⟩ | ⟨hhl, hD1, hC0, hB4⟩ | ⟨hhl, hD1, hB0, hC3⟩
  · -- (5, 1): D < B, D < C -> F1
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have heval : pTup (outCountsHL .h51 B C D) = (1, D, B - D, D, C - D) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      simp only [↓reduceIte]
      rw [show (2 * (1 + B + C) + D) / 2 = 1 + B + C + D / 2 by omega]
      have h := tup_of_ovAt (c0 := 1) (c1 := B) (c2 := C) (c3 := C) (c4 := B) (c5 := D + 1)
        (m := 1 + B + C + D / 2)
        (a05 := 1) (a04 := 0) (a15 := D) (a03 := 0) (a14 := B - D) (a25 := 0)
        (a02 := 0) (a13 := 0) (a24 := D) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := C - D) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; left
    have hA : t.1 = 1 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * (1 + B + C) + D = n := by
      dsimp only [B, C, D]; have := hv.2.1; rw [tupSum_eq] at this ⊢; omega
    dsimp only [tupSum]; omega
  · -- (4, 1): D = 0, 1 <= C -> F2
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have heval : pTup (outCountsHL .h41 B C D) = (0, 1, B - 2, 1, C) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      rw [hD0]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [show (2 * (0 + B + C) + 0) / 2 = B + C by omega]
      have h := tup_of_ovAt (c0 := 1) (c1 := B - 2) (c2 := C + 1) (c3 := C) (c4 := B) (c5 := 0)
        (m := B + C)
        (a05 := 0) (a04 := 1) (a15 := 0) (a03 := 0) (a14 := B - 2) (a25 := 0)
        (a02 := 0) (a13 := 0) (a24 := 1) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := C) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; right; left
    have hA : t.1 = 0 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * (B + C) = n := by
      dsimp only [B, C, D] at hD0 ⊢; have := hv.2.1; rw [tupSum_eq] at this hD0; omega
    dsimp only [tupSum]; omega
  · -- (4, 2): C = D, 1 <= B <= D -> F3
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have heval : pTup (outCountsHL .h42 B C D) = (0, B, D - B, B, 0) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      rw [hCD]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [show (2 * (0 + B + D) + D) / 2 = B + D + D / 2 by omega]
      have h := tup_of_ovAt (c0 := 0) (c1 := B) (c2 := D) (c3 := D) (c4 := B) (c5 := D)
        (m := B + D + D / 2)
        (a05 := 0) (a04 := 0) (a15 := B) (a03 := 0) (a14 := 0) (a25 := D - B)
        (a02 := 0) (a13 := 0) (a24 := B) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := 0) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; right; right; left
    have hA : t.1 = 0 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * (B + C) + D = n := by
      dsimp only [B, C, D]; have := hv.2.1; rw [tupSum_eq] at this ⊢; omega
    omega
  · -- (3, 3): C = D -> F3
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have hB0 : B = 0 := hvH.1.1
    have heval : pTup (outCountsHL .h33 B C D) = (0, 0, D, 0, 0) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      rw [hCD, hB0]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [show (2 * (0 + 0 + D) + D) / 2 = D + D / 2 by omega]
      have h := tup_of_ovAt (c0 := 0) (c1 := 0) (c2 := D) (c3 := D) (c4 := 0) (c5 := D)
        (m := D + D / 2)
        (a05 := 0) (a04 := 0) (a15 := 0) (a03 := 0) (a14 := 0) (a25 := D)
        (a02 := 0) (a13 := 0) (a24 := 0) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := 0) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; right; right; left
    have hA : t.1 = 0 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * (B + C) + D = n := by
      dsimp only [B, C, D]; have := hv.2.1; rw [tupSum_eq] at this ⊢; omega
    omega
  · -- (4, 1): D = 1, C = 0, 4 <= B -> F4
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have hA : t.1 = 0 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * B + 1 = n := by
      dsimp only [B, C, D] at hD1 hC0 ⊢; have := hv.2.1; rw [tupSum_eq] at this hD1; omega
    have heval : pTup (outCountsHL .h41 B C D) = (1, 0, n / 2 - 2, 1, 0) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      rw [hD1, hC0]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [show (2 * (0 + B + 0) + 1) / 2 = B by omega]
      have h := tup_of_ovAt (c0 := 1) (c1 := B - 2) (c2 := 0 + 1) (c3 := 0) (c4 := B) (c5 := 1)
        (m := B)
        (a05 := 1) (a04 := 0) (a15 := 0) (a03 := 0) (a14 := n / 2 - 2) (a25 := 0)
        (a02 := 0) (a13 := 0) (a24 := 1) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := 0) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; right; right; right
    exact ⟨by omega, hn, Or.inr rfl⟩
  · -- (5, 2): D = 1, B = 0, 3 <= C -> F4
    rw [hhl] at hvH ⊢
    simp only [validHBCD, HiLo.hi] at hvH
    have hA : t.1 = 1 := by
      have hhi := hiLoOf_hi_eq_five_ite hv.1 ht5
      rw [hhl] at hhi; simpa [HiLo.hi] using hhi.symm
    have hn' : 2 * (1 + C) + 1 = n := by
      dsimp only [B, C, D] at hD1 hB0 ⊢; have := hv.2.1; rw [tupSum_eq] at this hD1; omega
    have heval : pTup (outCountsHL .h52 B C D) = (0, 2, 0, 0, n / 2 - 2) := by
      dsimp only [pTup, outCountsHL, countsHL, HiLo.hi]
      rw [hD1, hB0]
      simp only [↓reduceIte]
      rw [show (2 * (1 + 0 + C) + 1) / 2 = 1 + C by omega]
      have h := tup_of_ovAt (c0 := 0) (c1 := 0 + 2) (c2 := C - 1) (c3 := C) (c4 := 0) (c5 := 1 + 1)
        (m := 1 + C)
        (a05 := 0) (a04 := 0) (a15 := 2) (a03 := 0) (a14 := 0) (a25 := 0)
        (a02 := 0) (a13 := 0) (a24 := 0) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := n / 2 - 2) (a34 := 0) (a45 := 0)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
        (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      simpa using h
    rw [heval]; right; right; right
    exact ⟨by omega, hn, Or.inl rfl⟩

-- Step 4a: Exact behavior of `t5` (first coordinate) under `nextT`!
private lemma nextT_t5_le {n : ℕ} {t : Tup} (hv : validTup n t) :
    (1 ≤ t.1 → (nextT n t).1 ≤ t.1 ∧ ((nextT n t).1 = t.1 ↔ 1 ≤ t.2.2.2.2)) ∧
    (t.1 = 0 → (nextT n t).1 ≤ 1) := by
  have hc05 : (nextT n t).1 = min (min (fastCount n t 0) (fastCount n t 5)) (n / 2) := by
    unfold nextT pairCounts; dsimp only; rw [ovI_eq]; omega
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  rcases hv with ⟨hk, h2k, hk1⟩
  rw [hc05]
  unfold tupSum at hk h2k hk1
  dsimp only at *
  constructor
  · intro h5
    have hhi : hiOf (t5, t4, t3, t2, t1) = 5 := by unfold hiOf; dsimp only; split_ifs <;> omega
    by_cases ht1 : 1 ≤ t1
    · have hlo : loOf (t5, t4, t3, t2, t1) = 1 := by unfold loOf; dsimp only; split_ifs <;> omega
      have hc0 : fastCount n (t5, t4, t3, t2, t1) 0 = t5 := by simp [fastCount, hhi, hlo]
      have hc5 : fastCount n (t5, t4, t3, t2, t1) 5 = (n - 2 * (t5 + t4 + t3 + t2 + t1)) + t5 := by
        simp [fastCount, tupSum, hhi, hlo]
      rw [hc0, hc5]; exact ⟨by omega, ⟨fun _ => ht1, fun _ => by omega⟩⟩
    · have hlo : loOf (t5, t4, t3, t2, t1) ≠ 1 := by unfold loOf; dsimp only; split_ifs <;> omega
      have hc0 : fastCount n (t5, t4, t3, t2, t1) 0 = t5 - 1 := by simp [fastCount, hhi, hlo]
      rw [hc0]; exact ⟨by omega, ⟨fun h => by omega, fun h => absurd h ht1⟩⟩
  · intro h5
    have hc0_le : fastCount n (t5, t4, t3, t2, t1) 0 ≤ 1 := by
      simp only [fastCount, h5]; split_ifs <;> omega
    omega

-- Step 4a: Every cycle where ALL nodes have `t5 >= 1` is in `F1` (`KnownCyc`)!
set_option maxHeartbeats 400000 in
private lemma cyc_all_t5_pos_known {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hc : IsTupCyc n t)
    (hall5 : ∀ j, 1 ≤ ((nextT n)^[j] t).1) : KnownCyc n t := by
  rcases hc with ⟨hv, p, hp, hcyc, hval⟩
  -- Since `t5` is non-increasing along the cycle, it must be CONSTANT, so `t1 >= 1` at EVERY node!
  have h5_mono : ∀ j, ((nextT n)^[j + 1] t).1 ≤ ((nextT n)^[j] t).1 := by
    intro j
    have hvj := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1
    rw [Function.iterate_succ_apply']
    exact ((nextT_t5_le hvj).1 (hall5 j)).1
  have h5_const : ∀ j, ((nextT n)^[j] t).1 = t.1 := by
    have hle : ∀ a b, a ≤ b → ((nextT n)^[b] t).1 ≤ ((nextT n)^[a] t).1 := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · exact (h5_mono b).trans (ih (by omega))
    intro j
    have h1 := hle 0 j (by omega)
    have hmod : ((nextT n)^[j % p] t).1 = ((nextT n)^[j] t).1 := by
      have hper : ∀ q r, (nextT n)^[q * p + r] t = (nextT n)^[r] t := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p + r = p + (q * p + r) by ring, Function.iterate_add_apply, ih]
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
      have hdiv := hper (j / p) (j % p)
      rw [Nat.div_add_mod'] at hdiv
      rw [hdiv]
    have h2 := hle (j % p) p (by exact Nat.le_of_lt (Nat.mod_lt j (by omega)))
    rw [hcyc] at h2
    have h3 := hle 0 (j % p) (by omega)
    simp only [Function.iterate_zero_apply] at h1 h2 h3
    omega
  have hall1 : ∀ j, 1 ≤ ((nextT n)^[j] t).2.2.2.2 := by
    intro j
    have hvj := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1
    have heq : (nextT n ((nextT n)^[j] t)).1 = ((nextT n)^[j] t).1 := by
      rw [← Function.iterate_succ_apply' (nextT n), h5_const (j + 1), h5_const j]
    exact ((nextT_t5_le hvj).1 (hall5 j)).2.mp heq
  -- At every node `(hi, lo) = (5, 1)`, so `c = (A, B, C, C, B, A + D)` and `D' <= D`!
  have h51_step : ∀ s : Tup, validTup n s → 1 ≤ s.1 → 1 ≤ s.2.2.2.2 →
      let A := s.1; let B := s.2.2.2.2 + s.2.1; let C := s.2.2.2.1 + s.2.2.1
      let D := n - 2 * tupSum s
      fastCount n s 0 = A ∧ fastCount n s 1 = B ∧ fastCount n s 2 = C ∧
      fastCount n s 3 = C ∧ fastCount n s 4 = B ∧ fastCount n s 5 = A + D := by
    intro ⟨s5, s4, s3, s2, s1⟩ _ hs5 hs1
    dsimp only at hs5 hs1
    have hhi : hiOf (s5, s4, s3, s2, s1) = 5 := by unfold hiOf; dsimp only; split_ifs <;> omega
    have hlo : loOf (s5, s4, s3, s2, s1) = 1 := by unfold loOf; dsimp only; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [fastCount, tupSum, hhi, hlo]; try omega)
  have hD_mono : ∀ s : Tup, validTup n s → 1 ≤ s.1 → 1 ≤ s.2.2.2.2 →
      n - 2 * tupSum (nextT n s) ≤ n - 2 * tupSum s := by
    intro s hvs hs5 hs1
    have hc := h51_step s hvs hs5 hs1
    have hp0 := pairCounts_out0_eq (fastCount n s 0) (fastCount n s 1) (fastCount n s 2)
      (fastCount n s 3) (fastCount n s 4) (fastCount n s 5)
    have hps := pairCounts_sum (fastCount n s 0) (fastCount n s 1) (fastCount n s 2)
      (fastCount n s 3) (fastCount n s 4) (fastCount n s 5)
    have hsum := fastCount_sum hvs.1 hvs.2.1
    dsimp only at hp0 hps
    rw [hsum] at hp0 hps
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at hp0
    have h2k := hvs.2.1
    have hks : tupSum (nextT n s) + (pairCounts (fastCount n s 0) (fastCount n s 1)
        (fastCount n s 2) (fastCount n s 3) (fastCount n s 4) (fastCount n s 5) (n / 2)).2.2.2.2.2 =
        n / 2 := by
      unfold nextT tupSum; dsimp only; exact hps
    have h0le : (pairCounts (fastCount n s 0) (fastCount n s 1) (fastCount n s 2)
        (fastCount n s 3) (fastCount n s 4) (fastCount n s 5) (n / 2)).2.2.2.2.2 ≤
        (n - 2 * tupSum s) / 2 := by
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hp0]; clear hp0
      have h2k' := h2k; rw [tupSum_eq] at h2k' ⊢
      apply max6_le <;> omega
    omega
  -- Hence `D` is constant along the cycle!
  have hD_const : ∀ j, n - 2 * tupSum ((nextT n)^[j] t) = n - 2 * tupSum t := by
    have hle : ∀ a b, a ≤ b →
        n - 2 * tupSum ((nextT n)^[b] t) ≤ n - 2 * tupSum ((nextT n)^[a] t) := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · rw [Function.iterate_succ_apply']
          have hvb := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ b).1
          exact (hD_mono _ hvb (hall5 b) (hall1 b)).trans (ih (by omega))
    intro j
    have hper : ∀ q r, (nextT n)^[q * p + r] t = (nextT n)^[r] t := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * p + r = p + (q * p + r) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
    have hmod : (nextT n)^[j % p] t = (nextT n)^[j] t := by
      have := hper (j / p) (j % p); rw [Nat.div_add_mod'] at this; exact this.symm
    have h1 := hle 0 (j % p) (by omega)
    have h2 := hle (j % p) p (Nat.le_of_lt (Nat.mod_lt j (by omega)))
    rw [hcyc] at h2; rw [← hmod]
    simp only [Function.iterate_zero_apply] at h1 h2
    omega
  -- At every node `s = (nextT n)^[j] t`: since `D' = D` and `t1' >= 1`, we MUST have `C > D`!
  have hallC : ∀ j, n - 2 * tupSum t < ((nextT n)^[j] t).2.2.2.1 + ((nextT n)^[j] t).2.2.1 := by
    intro j
    set s := (nextT n)^[j] t
    have hvs := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1
    have hs5 : 1 ≤ s.1 := hall5 j
    have hs1 : 1 ≤ s.2.2.2.2 := hall1 j
    have hs1' : 1 ≤ (nextT n s).2.2.2.2 := by
      rw [← Function.iterate_succ_apply' (nextT n)]; exact hall1 (j + 1)
    have hDeq : n - 2 * tupSum (nextT n s) = n - 2 * tupSum s := by
      rw [← Function.iterate_succ_apply' (nextT n), hD_const (j + 1), hD_const j]
    have hDs : n - 2 * tupSum s = n - 2 * tupSum t := hD_const j
    rw [← hDs]
    have hc := h51_step s hvs hs5 hs1
    have hps := pairCounts_sum (fastCount n s 0) (fastCount n s 1) (fastCount n s 2)
      (fastCount n s 3) (fastCount n s 4) (fastCount n s 5)
    have hsum := fastCount_sum hvs.1 hvs.2.1
    dsimp only at hps; rw [hsum] at hps
    have ht1_eq : (nextT n s).2.2.2.2 =
        (pairCounts s.1 (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1)
          (s.2.2.2.1 + s.2.2.1) (s.2.2.2.2 + s.2.1) (s.1 + (n - 2 * tupSum s)) (n / 2)).2.2.2.2.1 := by
      unfold nextT
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    have hout0_eq : (pairCounts s.1 (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1)
          (s.2.2.2.1 + s.2.2.1) (s.2.2.2.2 + s.2.1) (s.1 + (n - 2 * tupSum s)) (n / 2)).2.2.2.2.2 =
        (n - 2 * tupSum s) / 2 := by
      have : tupSum (nextT n s) + (pairCounts (fastCount n s 0) (fastCount n s 1) (fastCount n s 2)
          (fastCount n s 3) (fastCount n s 4) (fastCount n s 5) (n / 2)).2.2.2.2.2 = n / 2 := by
        unfold nextT tupSum; dsimp only; exact hps
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at this
      have := hvs.2.1; omega
    set A := s.1; set B := s.2.2.2.2 + s.2.1; set C := s.2.2.2.1 + s.2.2.1; set D := n - 2 * tupSum s
    have hsn : A + B + C + C + B + (A + D) = n := by
      dsimp only [A, B, C, D]; have h2k : 2 * tupSum s ≤ n := hvs.2.1; rw [tupSum_eq] at h2k ⊢; omega
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hp0 := pairCounts_out0_eq A B C C B (A + D)
    dsimp only at hp0; rw [hsn, hout0_eq] at hp0
    have hDge : D / 2 ≤ max (n / 2 - max 0 (A + D + B + C + C + B))
        (max (n / 2 - max A (A + D + B + C + C))
          (max (n / 2 - max (A + B) (A + D + B + C))
            (max (n / 2 - max (A + B + C) (A + D + B))
              (max (n / 2 - max (A + B + C + C) (A + D))
                (n / 2 - max (A + B + C + C + B) 0))))) := hp0.le
    clear hp0
    simp only [le_max_iff] at hDge
    have hCD_or : D ≤ C ∨ C = 0 := by
      rcases hDge with h | h | h | h | h | h <;> omega
    by_contra hnot
    have hz01 : ovAt A B C C B (A + D) (n / 2) 0 1 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz12 : ovAt A B C C B (A + D) (n / 2) 1 2 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz23 : ovAt A B C C B (A + D) (n / 2) 2 3 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz34 : ovAt A B C C B (A + D) (n / 2) 3 4 = 0 := by
      rcases hCD_or with h | h <;> (simp only [ovAt, ovI_eq, lowC, highC]; omega)
    have hz45 : ovAt A B C C B (A + D) (n / 2) 4 5 = 0 := by
      rcases hCD_or with h | h <;> (simp only [ovAt, ovI_eq, lowC, highC]; omega)
    rw [ht1_eq, pairCounts_eq_ovAt] at hs1'; dsimp only at hs1'; omega
  -- And if `B <= D` at `s = (nextT n)^[j] t`, then `C' <= D` at `nextT n s`, contradicting `hallC (j + 1)`!
  have hallB : ∀ j, n - 2 * tupSum t < ((nextT n)^[j] t).2.2.2.2 + ((nextT n)^[j] t).2.1 := by
    intro j
    set s := (nextT n)^[j] t
    have hvs := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1
    have hs5 : 1 ≤ s.1 := hall5 j
    have hs1 : 1 ≤ s.2.2.2.2 := hall1 j
    have hC : n - 2 * tupSum t < s.2.2.2.1 + s.2.2.1 := hallC j
    have hC' : n - 2 * tupSum t < (nextT n s).2.2.2.1 + (nextT n s).2.2.1 := by
      rw [← Function.iterate_succ_apply' (nextT n)]; exact hallC (j + 1)
    have hDs : n - 2 * tupSum s = n - 2 * tupSum t := hD_const j
    rw [← hDs] at hC hC' ⊢
    have hc := h51_step s hvs hs5 hs1
    set A := s.1; set B := s.2.2.2.2 + s.2.1; set C := s.2.2.2.1 + s.2.2.1; set D := n - 2 * tupSum s
    have hsn : A + B + C + C + B + (A + D) = n := by
      dsimp only [A, B, C, D]; have h2k : 2 * tupSum s ≤ n := hvs.2.1; rw [tupSum_eq] at h2k ⊢; omega
    have hC'_eq : (nextT n s).2.2.2.1 + (nextT n s).2.2.1 =
        (pairCounts A B C C B (A + D) (n / 2)).2.2.2.1 +
        (pairCounts A B C C B (A + D) (n / 2)).2.2.1 := by
      unfold nextT
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    rw [hC'_eq, pairCounts_eq_ovAt] at hC'; dsimp only at hC'
    by_contra hnot
    have hBD : B ≤ D := by omega
    have hz03 : ovAt A B C C B (A + D) (n / 2) 0 3 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz14 : ovAt A B C C B (A + D) (n / 2) 1 4 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz02 : ovAt A B C C B (A + D) (n / 2) 0 2 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz13 : ovAt A B C C B (A + D) (n / 2) 1 3 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have hz35 : ovAt A B C C B (A + D) (n / 2) 3 5 = 0 := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have h25 : ovAt A B C C B (A + D) (n / 2) 2 5 = D - B := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    have h24 : ovAt A B C C B (A + D) (n / 2) 2 4 = B := by simp only [ovAt, ovI_eq, lowC, highC]; omega
    omega
  -- Now apply `s = (nextT n)^[p - 1] t`, so `t = nextT n s`, and compute `nextT n s` directly!
  set s := (nextT n)^[p - 1] t
  have ht_eq : t = nextT n s := by
    have : (nextT n)^[p] t = nextT n s := by
      rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply']
    rw [← hcyc, this]
  have hvs := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ (p - 1)).1
  have hs5 : 1 ≤ s.1 := hall5 (p - 1)
  have hs1 : 1 ≤ s.2.2.2.2 := hall1 (p - 1)
  have hDs : n - 2 * tupSum s = n - 2 * tupSum t := hD_const (p - 1)
  have hBs : n - 2 * tupSum t < s.2.2.2.2 + s.2.1 := hallB (p - 1)
  have hCs : n - 2 * tupSum t < s.2.2.2.1 + s.2.2.1 := hallC (p - 1)
  rw [← hDs] at hBs hCs
  have hc := h51_step s hvs hs5 hs1
  set A := s.1; set B := s.2.2.2.2 + s.2.1; set C := s.2.2.2.1 + s.2.2.1; set D := n - 2 * tupSum s
  have hsn : 2 * (A + B + C) + D = n := by
    dsimp only [A, B, C, D]; have h2k : 2 * tupSum s ≤ n := hvs.2.1; rw [tupSum_eq] at h2k ⊢; omega
  have hstep : nextT n s = (A, D, B - D, D, C - D) := by
    unfold nextT
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    have h := tup_of_ovAt (c0 := A) (c1 := B) (c2 := C) (c3 := C) (c4 := B) (c5 := A + D)
      (m := n / 2)
      (a05 := A) (a04 := 0) (a15 := D) (a03 := 0) (a14 := B - D) (a25 := 0)
      (a02 := 0) (a13 := 0) (a24 := D) (a35 := 0) (a01 := 0) (a12 := 0) (a23 := C - D) (a34 := 0) (a45 := 0)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega) (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
      (by simp only [ovAt, ovI_eq, lowC, highC]; omega)
    simpa using h
  rw [ht_eq, hstep]
  left
  dsimp only [tupSum]; omega

-- Step 4b: Every cycle for `n >= 9` lies in `KnownCyc n`!
private lemma isTupCyc_implies_knownCyc {n : ℕ} {t : Tup} (hn : 9 ≤ n) (hc : IsTupCyc n t) :
    KnownCyc n t := by
  by_cases hall5 : ∀ j, 1 ≤ ((nextT n)^[j] t).1
  · exact cyc_all_t5_pos_known hn hc hall5
  · -- Some node on the cycle has `t5 = 0`, so ALL nodes on the cycle have `t5 <= 1`!
    push Not at hall5
    obtain ⟨j0, hj0⟩ := hall5
    have ht5_le1 : ∀ j, ((nextT n)^[j] t).1 ≤ 1 := by
      rcases hc with ⟨hv, p, hp, hcyc, hval⟩
      have hper : ∀ q r, (nextT n)^[q * p + r] t = (nextT n)^[r] t := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p + r = p + (q * p + r) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
      have hfrom0 : ∀ d, ((nextT n)^[j0 + d] t).1 ≤ 1 := by
        intro d
        induction d with
        | zero => simp only [Nat.add_zero]; omega
        | succ d ih =>
          rw [show j0 + (d + 1) = (j0 + d) + 1 by omega, Function.iterate_succ_apply']
          have hv' := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ (j0 + d)).1
          have hstep := nextT_t5_le hv'
          by_cases h0 : ((nextT n)^[j0 + d] t).1 = 0
          · exact hstep.2 h0
          · exact (hstep.1 (by omega)).1.trans ih
      intro j
      set q := j0 / p + 1
      have hq : j0 ≤ q * p + j := by
        have : j0 < q * p := by
          have := Nat.lt_div_mul_add (a := j0) (b := p) (by omega)
          dsimp only [q]; nlinarith
        omega
      have heq := hper q j
      rw [← heq, show q * p + j = j0 + (q * p + j - j0) by omega]
      exact hfrom0 (q * p + j - j0)
    -- Every node on the cycle has `phiHD` constant!
    rcases hc with ⟨hv, p, hp, hcyc, hval⟩
    have hphi_of : ∀ s : Tup, validTup n s → s.1 ≤ 1 →
        phiHD (hiLoOf (nextT n s)) (n - 2 * tupSum (nextT n s)) ≤
          phiHD (hiLoOf s) (n - 2 * tupSum s) := by
      intro s hvs hs5
      have hvH := validHBCD_of_tup hn hvs hs5
      have hstep := phiHD_le_step hvH
      have hce := countsHL_eq_fastCount hvs hs5
      have hA := hiLoOf_hi_eq_five_ite hvs.1 hs5
      have h2 : 2 * ((if (hiLoOf s).hi = 5 then 1 else 0) + (s.2.2.2.2 + s.2.1) +
          (s.2.2.2.1 + s.2.2.1)) + (n - 2 * tupSum s) = n := by
        rw [hA]; have := hvs.2.1; rw [tupSum_eq] at this ⊢; omega
      have hne : nextT n s = pTup (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
          (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)) := by
        dsimp only [nextT, outCountsHL, pTup]; rw [h2, hce]
      have hDu : n - 2 * tupSum (nextT n s) =
          2 * (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
            (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)).2.2.2.2.2 + (n - 2 * tupSum s) % 2 := by
        have hps := outCountsHL_sum hvH
        rw [h2] at hps
        rw [hne]; dsimp only [pTup, tupSum] at hps ⊢; have := hvs.2.1; omega
      rw [hDu, hne]
      exact hstep
    have hphi_const : ∀ j,
        phiHD (hiLoOf ((nextT n)^[j] t)) (n - 2 * tupSum ((nextT n)^[j] t)) =
          phiHD (hiLoOf t) (n - 2 * tupSum t) := by
      have hle : ∀ a b, a ≤ b →
          phiHD (hiLoOf ((nextT n)^[b] t)) (n - 2 * tupSum ((nextT n)^[b] t)) ≤
            phiHD (hiLoOf ((nextT n)^[a] t)) (n - 2 * tupSum ((nextT n)^[a] t)) := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact le_rfl
        | succ b ih =>
          by_cases h : a = b + 1
          · subst h; exact le_rfl
          · rw [Function.iterate_succ_apply']
            have hvb := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ b).1
            exact (hphi_of _ hvb (ht5_le1 b)).trans (ih (by omega))
      intro j
      have hper : ∀ q r, (nextT n)^[q * p + r] t = (nextT n)^[r] t := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p + r = p + (q * p + r) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
      have hmod : (nextT n)^[j % p] t = (nextT n)^[j] t := by
        have := hper (j / p) (j % p); rw [Nat.div_add_mod'] at this; exact this.symm
      have h1 := hle 0 (j % p) (by omega)
      have h2 := hle (j % p) p (Nat.le_of_lt (Nat.mod_lt j (by omega)))
      rw [hcyc] at h2; rw [← hmod]
      simp only [Function.iterate_zero_apply] at h1 h2
      omega
    -- If ANY node on the cycle is in `inCore`, then the next node is in `KnownCyc`, and since
    -- `KnownCyc` is closed under `nextT n`, EVERY node on the cycle (including `t`) is in `KnownCyc`!
    by_cases hex : ∃ j, inCore (hiLoOf ((nextT n)^[j] t))
        (((nextT n)^[j] t).2.2.2.2 + ((nextT n)^[j] t).2.1)
        (((nextT n)^[j] t).2.2.2.1 + ((nextT n)^[j] t).2.2.1)
        (n - 2 * tupSum ((nextT n)^[j] t))
    · obtain ⟨j, hj⟩ := hex
      have hkn1 : KnownCyc n ((nextT n)^[j + 1] t) := by
        rw [Function.iterate_succ_apply']
        exact inCore_implies_knownCyc hn (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1 (ht5_le1 j) hj
      have hkn_all : ∀ d, KnownCyc n ((nextT n)^[j + 1 + d] t) := by
        intro d
        induction d with
        | zero => simpa using hkn1
        | succ d ih =>
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, Function.iterate_succ_apply']
          exact (knownCyc_next_and_inv hn ih).1
      have hper : ∀ q, (nextT n)^[q * p] t = t := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p = p + q * p by ring, Function.iterate_add_apply, ih, hcyc]
      set q := (j + 1) / p + 1
      have hq : j + 1 ≤ q * p := by
        have := Nat.lt_div_mul_add (a := j + 1) (b := p) (by omega)
        dsimp only [q]; nlinarith
      have h := hkn_all (q * p - (j + 1))
      rw [show j + 1 + (q * p - (j + 1)) = q * p by omega, hper q] at h
      exact h
    · -- Otherwise NO node on the cycle is in `inCore`: `rankTag` strictly decreases around the cycle!
      push Not at hex
      let R : ℕ → ℕ := fun j =>
        let s := (nextT n)^[j] t
        rankTag (tagFn (hiLoOf s) (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s))
      have hdec : ∀ j, R (j + 1) < R j := by
        intro j
        set s := (nextT n)^[j] t
        have hvs : validTup n s := (isTupCyc_iter ⟨hv, p, hp, hcyc, hval⟩ j).1
        have hs5 : s.1 ≤ 1 := ht5_le1 j
        have hvH := validHBCD_of_tup hn hvs hs5
        have hce := countsHL_eq_fastCount hvs hs5
        have hA := hiLoOf_hi_eq_five_ite hvs.1 hs5
        have h2 : 2 * ((if (hiLoOf s).hi = 5 then 1 else 0) + (s.2.2.2.2 + s.2.1) +
            (s.2.2.2.1 + s.2.2.1)) + (n - 2 * tupSum s) = n := by
          rw [hA]; have h2k : 2 * tupSum s ≤ n := hvs.2.1; rw [tupSum_eq] at h2k ⊢; omega
        have hne : (nextT n)^[j + 1] t = pTup (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
            (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)) := by
          rw [Function.iterate_succ_apply']
          dsimp only [nextT, outCountsHL, pTup]; rw [h2, hce]
        have hDu : n - 2 * tupSum ((nextT n)^[j + 1] t) =
            pD (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
              (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)) (n - 2 * tupSum s) := by
          have hps := outCountsHL_sum hvH
          rw [h2] at hps
          rw [hne]; dsimp only [pTup, pD, tupSum] at hps ⊢; have h2k : 2 * tupSum s ≤ n := hvs.2.1; omega
        have hstep := rank_lt_of_phi_eq (hiLoOf s) (s.2.2.2.2 + s.2.1)
          (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s) hvH (hex j)
        have hc' : ¬ inCore (hiLoOf (pTup (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
            (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s))))
            (pB (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)))
            (pC (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s)))
            (pD (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s))
              (n - 2 * tupSum s)) := by
          have h := hex (j + 1); rw [hDu, hne] at h; simpa only [pB, pC, pTup] using h
        have hphi_eq : phiHD (hiLoOf (pTup (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1)
            (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s))))
            (pD (outCountsHL (hiLoOf s) (s.2.2.2.2 + s.2.1) (s.2.2.2.1 + s.2.2.1) (n - 2 * tupSum s))
              (n - 2 * tupSum s)) = phiHD (hiLoOf s) (n - 2 * tupSum s) := by
          rw [← hDu, ← hne, hphi_const (j + 1), hphi_const j]
        have hr := hstep hc' hphi_eq
        dsimp only [R]
        rw [hDu, hne]
        simpa only [pB, pC, pTup] using hr
      have hlt : ∀ k, 1 ≤ k → R k < R 0 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; exact hdec 0
          · exact (hdec k).trans (ih (by omega))
      have hRp : R p = R 0 := by dsimp only [R]; rw [hcyc, Function.iterate_zero_apply]
      have := hlt p hp
      omega

/-! ### Section 5: Bijection between `IsRep n` and `nextT n`-cycles, plus small cases `n = 0..8` -/

private lemma a_zero : a 0 = 0 := by
  have hempty : {x : ℕ | IsRep 0 x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hnd, _⟩
    unfold numDigits at hnd
    by_cases hx0 : x = 0
    · simp [hx0] at hnd
    · simp only [hx0, ↓reduceIte] at hnd
      exact hx0 (Nat.digits_eq_nil_iff_eq_zero.mp (List.eq_nil_of_length_eq_zero hnd))
  simp [a, hempty]

private lemma a_one : a 1 = 1 := by
  have hset : {x : ℕ | IsRep 1 x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnd, ⟨k, hk, hcyc, _⟩, _⟩
      by_contra hx0
      have hlen1 : (Nat.digits 6 x).length = 1 := by simpa [numDigits, hx0] using hnd
      have hkap0 : kaprekar x = 0 := by
        cases hd : Nat.digits 6 x with
        | nil => simp [hd] at hlen1
        | cons d l =>
          cases l with
          | nil => simp [kaprekar, hd]
          | cons _ _ => simp [hd] at hlen1
      have h00 : kaprekar 0 = 0 := by decide
      have hiter0 : ∀ j, 1 ≤ j → kaprekar^[j] x = 0 := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases hj0 : j = 0
          · subst hj0; simpa using hkap0
          · rw [Function.iterate_succ_apply', ih (by omega), h00]
      rw [hiter0 k hk] at hcyc
      exact hx0 hcyc.symm
    · rintro rfl
      have h00 : kaprekar 0 = 0 := by decide
      have hiter : ∀ j, kaprekar^[j] 0 = 0 := by
        intro j; induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, h00]
      exact ⟨by simp [numDigits], ⟨1, le_rfl, by simpa using h00, fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simp [numDigits]⟩, fun j => by rw [hiter j]⟩
  simp [a, hset]

private lemma kapVal_iter_eq {n : ℕ} {t : Tup} (hn : 2 ≤ n) (hc : IsTupCyc n t) :
    ∀ j, kaprekar^[j] (kapVal n t) = kapVal n ((nextT n)^[j] t) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hvj := (isTupCyc_iter hc j).1
    have hvj1 := (isTupCyc_iter hc (j + 1)).1
    rw [Function.iterate_succ_apply'] at hvj1
    exact kaprekar_kapVal hn hvj hvj1.1

private lemma isRep_iff_tupCyc {n x : ℕ} (hn : 2 ≤ n) :
    IsRep n x ↔ ∃ t, IsTupCyc n t ∧ kapVal n t = x ∧ ∀ j, kapVal n t ≤ kapVal n ((nextT n)^[j] t) := by
  constructor
  · rintro ⟨hnd, ⟨p, hp, hcyc, hall⟩, hmin⟩
    -- Let `t_prev = diffTup (kaprekar^[p - 1] x)`, so `kapVal n t_prev = kaprekar^[p] x = x`!
    set y := kaprekar^[p - 1] x
    have hy_nd : numDigits y = n := hall (p - 1) (by omega)
    have hy_kap : kaprekar y = x := by
      have : kaprekar^[p] x = kaprekar y := by
        rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply']
      rw [← this, hcyc]
    -- Show `∀ j, validTup n (diffTup (kaprekar^[j] y))`!
    have hall_nd : ∀ j, numDigits (kaprekar^[j] x) = n := by
      intro j
      have hper : ∀ q r, kaprekar^[q * p + r] x = kaprekar^[r] x := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p + r = p + (q * p + r) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
      have hmod : kaprekar^[j % p] x = kaprekar^[j] x := by
        have := hper (j / p) (j % p); rw [Nat.div_add_mod'] at this; exact this.symm
      rw [← hmod]
      exact hall (j % p) (Nat.mod_lt j (by omega))
    have hall_valid : ∀ z, numDigits z = n → numDigits (kaprekar z) = n →
        validTup n (diffTup z) ∧ kaprekar z = kapVal n (diffTup z) := by
      intro z hz hkz
      have h2k : 2 * tupSum (diffTup z) ≤ n := by
        have hz0 : z ≠ 0 := by intro h; subst h; simp [numDigits] at hz; omega
        set asc := (Nat.digits 6 z).insertionSort (· ≤ ·)
        have hlen : asc.length = n := by
          simp only [asc, List.length_insertionSort]; simpa [numDigits, hz0] using hz
        have hds := diffsOf_sorted_eq (L := asc) (List.pairwise_insertionSort (· ≤ ·) (Nat.digits 6 z))
          (fun d hd => Nat.digits_lt_base (by decide)
            ((List.perm_insertionSort (· ≤ ·) (Nat.digits 6 z)).mem_iff.mp hd))
        have hl := congrArg List.length hds
        simp only [diffsOf, List.length_zipWith, List.length_reverse, List.length_drop,
          List.length_take, List.length_append, deltasList_length, List.length_replicate, hlen] at hl
        have : min (n - (n - n / 2)) (n / 2) = n / 2 := by omega
        change 2 * tupSum (diffTupOfList asc) ≤ n; omega
      have hk1 : 1 ≤ tupSum (diffTup z) := by
        by_contra h0
        have hk0 : tupSum (diffTup z) = 0 := by omega
        have := kaprekar_eq_zero_of_tupSum_zero hn hz hk0
        rw [this] at hkz; simp [numDigits] at hkz; omega
      have hkv := kaprekar_eq_kapVal hn hz hk1
      have hvt : validTup n (diffTup z) := by
        by_contra hbad
        have := kapVal_lt_pow_of_invalid hn hk1 h2k hbad
        rw [← hkv, hkz] at this; omega
      exact ⟨hvt, hkv⟩
    set t := diffTup y
    have ⟨hvt, hkv⟩ := hall_valid y hy_nd (by rw [hy_kap]; exact hnd)
    rw [hy_kap] at hkv
    have hstep : ∀ j, validTup n ((nextT n)^[j] t) ∧ kaprekar^[j] x = kapVal n ((nextT n)^[j] t) := by
      intro j
      induction j with
      | zero => exact ⟨hvt, hkv⟩
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        rw [ih.2]
        have hdt := diffTup_kapVal ih.1
        have hnd1 : numDigits (kapVal n ((nextT n)^[j] t)) = n := numDigits_kapVal ih.1
        have hnd2 : numDigits (kaprekar (kapVal n ((nextT n)^[j] t))) = n := by
          rw [← ih.2]; simpa only [Function.iterate_succ_apply'] using hall_nd (j + 1)
        have ⟨hv1, hkv1⟩ := hall_valid _ hnd1 hnd2
        rw [hdt] at hv1 hkv1
        exact ⟨hv1, hkv1⟩
    have htp : (nextT n)^[p] t = t := by
      apply kapVal_inj (hstep p).1 hvt
      rw [← (hstep p).2, hcyc, ← hkv]
    have htc : IsTupCyc n t := ⟨hvt, p, hp, htp, fun j _ => (hstep j).1⟩
    refine ⟨t, htc, hkv.symm, fun j => ?_⟩
    rw [← (hstep j).2, ← hkv]; exact hmin j
  · rintro ⟨t, htc, rfl, hmin⟩
    rcases htc with ⟨hvt, p, hp, htp, hall⟩
    refine ⟨numDigits_kapVal hvt, ⟨p, hp, ?_, ?_⟩, ?_⟩
    · rw [kapVal_iter_eq hn ⟨hvt, p, hp, htp, hall⟩ p, htp]
    · intro j hj
      rw [kapVal_iter_eq hn ⟨hvt, p, hp, htp, hall⟩ j]
      exact numDigits_kapVal (hall j hj)
    · intro j
      rw [kapVal_iter_eq hn ⟨hvt, p, hp, htp, hall⟩ j]
      exact hmin j

-- Small cases `n = 2..8` via computable period-`<= 7` checker on the `<= 124` valid tuples!
private def tupLe (a b : Tup) : Bool :=
  if a.1 != b.1 then decide (a.1 ≤ b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 ≤ b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 ≤ b.2.2.1)
  else if a.2.2.2.1 != b.2.2.2.1 then decide (a.2.2.2.1 ≤ b.2.2.2.1)
  else decide (a.2.2.2.2 ≤ b.2.2.2.2)

private lemma tupLe_refl (a : Tup) : tupLe a a = true := by
  unfold tupLe; simp

private lemma tupLe_antisymm {a b : Tup} (h1 : tupLe a b = true) (h2 : tupLe b a = true) :
    a = b := by
  rcases a with ⟨a5, a4, a3, a2, a1⟩; rcases b with ⟨b5, b4, b3, b2, b1⟩
  unfold tupLe at h1 h2; dsimp only at h1 h2
  simp only [Prod.mk.injEq]
  split_ifs at h1 h2 <;> simp_all <;> omega

private lemma tupLe_total (a b : Tup) : tupLe a b = true ∨ tupLe b a = true := by
  rcases a with ⟨a5, a4, a3, a2, a1⟩; rcases b with ⟨b5, b4, b3, b2, b1⟩
  unfold tupLe; dsimp only
  split_ifs <;> simp_all <;> omega

private lemma tupLe_trans {a b c : Tup} (h1 : tupLe a b = true) (h2 : tupLe b c = true) :
    tupLe a c = true := by
  rcases a with ⟨a5, a4, a3, a2, a1⟩; rcases b with ⟨b5, b4, b3, b2, b1⟩
  rcases c with ⟨c5, c4, c3, c2, c1⟩
  unfold tupLe at h1 h2 ⊢; dsimp only at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> simp_all <;> omega

private def nextTF (n : ℕ) (t : Tup) : Tup :=
  let p := pairCountsF (fastCount n t 0) (fastCount n t 1) (fastCount n t 2)
    (fastCount n t 3) (fastCount n t 4) (fastCount n t 5) (n / 2)
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)

private lemma nextTF_eq (n : ℕ) (t : Tup) : nextTF n t = nextT n t := by
  unfold nextTF nextT; rw [pairCountsF_eq]

private def isPerLe7B (n : ℕ) (t : Tup) : Bool :=
  let rec go (k : ℕ) (cur : Tup) : Bool :=
    if !validTupB n cur then false
    else if cur == t then true
    else match k with
      | 0 => false
      | k' + 1 => go k' (nextTF n cur)
  validTupB n t && go 6 (nextTF n t)

private lemma isPerLe7B_sound {n : ℕ} {t : Tup} (h : isPerLe7B n t = true) :
    IsTupCyc n t ∧ ∃ p, 1 ≤ p ∧ p ≤ 7 ∧ (nextT n)^[p] t = t := by
  unfold isPerLe7B at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hvt, hgo⟩
  have hgo_lemma : ∀ k s, isPerLe7B.go n t k s = true →
      ∃ d, d ≤ k ∧ (nextT n)^[d] s = t ∧ ∀ j ≤ d, validTup n ((nextT n)^[j] s) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      unfold isPerLe7B.go at hs
      by_cases h1 : (!validTupB n s) = true
      · simp [h1] at hs
      · simp only [h1] at hs
        by_cases h2 : (s == t) = true
        · refine ⟨0, le_rfl, by simpa [beq_iff_eq] using h2, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simpa [validTupB_eq_true] using h1
        · simp [h2] at hs
    | succ k ih =>
      intro s hs
      unfold isPerLe7B.go at hs
      by_cases h1 : (!validTupB n s) = true
      · simp [h1] at hs
      · simp only [h1] at hs
        by_cases h2 : (s == t) = true
        · refine ⟨0, by omega, by simpa [beq_iff_eq] using h2, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simpa [validTupB_eq_true] using h1
        · simp only [h2, nextTF_eq] at hs
          obtain ⟨d, hd, heq, hall⟩ := ih (nextT n s) hs
          refine ⟨d + 1, by omega, by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
          cases j with
          | zero => simpa [validTupB_eq_true] using h1
          | succ j' => rw [Function.iterate_succ_apply]; exact hall j' (by omega)
  rw [nextTF_eq] at hgo
  obtain ⟨d, hd, heq, hall⟩ := hgo_lemma 6 (nextT n t) hgo
  have hv : validTup n t := (validTupB_eq_true n t).mp hvt
  have hcyc : (nextT n)^[d + 1] t = t := by rwa [Function.iterate_succ_apply]
  refine ⟨⟨hv, d + 1, by omega, hcyc, fun j hj => ?_⟩, d + 1, by omega, by omega, hcyc⟩
  cases j with
  | zero => exact hv
  | succ j' => rw [Function.iterate_succ_apply]; exact hall j' (by omega)

private def isLexRep7B (n : ℕ) (t : Tup) : Bool :=
  isPerLe7B n t &&
    tupLe t (nextTF n t) &&
    tupLe t ((nextTF n)^[2] t) &&
    tupLe t ((nextTF n)^[3] t) &&
    tupLe t ((nextTF n)^[4] t) &&
    tupLe t ((nextTF n)^[5] t) &&
    tupLe t ((nextTF n)^[6] t)

private def allValidTups (n : ℕ) : List Tup :=
  let m := n / 2
  (List.range (m + 1)).flatMap fun t5 =>
  (List.range (m + 1 - t5)).flatMap fun t4 =>
  (List.range (m + 1 - t5 - t4)).flatMap fun t3 =>
  (List.range (m + 1 - t5 - t4 - t3)).flatMap fun t2 =>
  (List.range (m + 1 - t5 - t4 - t3 - t2)).filterMap fun t1 =>
    let t := (t5, t4, t3, t2, t1)
    if validTupB n t then some t else none

private lemma mem_allValidTups {n : ℕ} {t : Tup} :
    t ∈ allValidTups n ↔ validTup n t := by
  rcases t with ⟨t5, t4, t3, t2, t1⟩
  simp only [allValidTups, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a5, _, a4, _, a3, _, a2, _, a1, _, h⟩
    by_cases hv : validTupB n (a5, a4, a3, a2, a1) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact (validTupB_eq_true n _).mp hv
    · simp [hv] at h
  · intro hv
    have h2k : t5 + t4 + t3 + t2 + t1 ≤ n / 2 := by
      have := hv.2.1; simp only [tupSum] at this; omega
    refine ⟨t5, by omega, t4, by omega, t3, by omega, t2, by omega, t1, by omega, ?_⟩
    simp [(validTupB_eq_true n _).mpr hv]

private def allStepsValid9 (n : ℕ) (t : Tup) : Bool :=
  let rec go (k : ℕ) (cur : Tup) : Bool :=
    if !validTupB n cur then false
    else match k with
      | 0 => true
      | k' + 1 => go k' (nextTF n cur)
  go 9 t

private lemma allStepsValid9_of_cyc {n : ℕ} {t : Tup} (hc : IsTupCyc n t) :
    allStepsValid9 n t = true := by
  have hgo : ∀ k s, (∀ j ≤ k, validTup n ((nextT n)^[j] s)) → allStepsValid9.go n k s = true := by
    intro k
    induction k with
    | zero =>
      intro s hs; unfold allStepsValid9.go
      have := (validTupB_eq_true n s).mpr (hs 0 le_rfl); simp [this]
    | succ k ih =>
      intro s hs; unfold allStepsValid9.go
      have h0 := (validTupB_eq_true n s).mpr (hs 0 (by omega))
      simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nextTF_eq]
      exact ih (nextT n s) (fun j hj => by rw [← Function.iterate_succ_apply]; exact hs (j + 1) (by omega))
  exact hgo 9 t (fun j _ => (isTupCyc_iter hc j).1)

private def checkSmallReach (n : ℕ) : Bool :=
  (allValidTups n).all fun t => !allStepsValid9 n t || isPerLe7B n ((nextTF n)^[9] t)

private def smallCount (n : ℕ) : ℕ :=
  ((allValidTups n).filter (isLexRep7B n)).length

private lemma nodup_range_flatMap {α : Type*} {k : ℕ} {f : ℕ → List α}
    (h1 : ∀ a, (f a).Nodup) (h2 : ∀ a b, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    ((List.range k).flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun a _ => h1 a,
    List.nodup_range.imp fun hab x ha hb => h2 _ _ hab x ha hb⟩

private lemma allValidTups_nodup (n : ℕ) : (allValidTups n).Nodup := by
  unfold allValidTups
  refine nodup_range_flatMap (fun a5 => ?_) (fun a b hab x hxa hxb => ?_)
  · refine nodup_range_flatMap (fun a4 => ?_) (fun a b hab x hxa hxb => ?_)
    · refine nodup_range_flatMap (fun a3 => ?_) (fun a b hab x hxa hxb => ?_)
      · refine nodup_range_flatMap (fun a2 => ?_) (fun a b hab x hxa hxb => ?_)
        · exact List.Nodup.filterMap (fun a a' x ha hb => by
            simp only [Option.mem_def] at ha hb
            split_ifs at ha hb
            simp only [Option.some.injEq] at ha hb
            have h := ha.trans hb.symm; simp only [Prod.mk.injEq] at h; exact h.2.2.2.2) List.nodup_range
        · simp only [List.mem_filterMap] at hxa hxb
          rcases hxa with ⟨_, _, ha⟩; rcases hxb with ⟨_, _, hb⟩
          split_ifs at ha hb
          simp only [Option.some.injEq] at ha hb
          have h := ha.trans hb.symm; simp only [Prod.mk.injEq] at h; exact hab h.2.2.2.1
      · simp only [List.mem_flatMap, List.mem_filterMap] at hxa hxb
        rcases hxa with ⟨_, _, _, _, ha⟩; rcases hxb with ⟨_, _, _, _, hb⟩
        split_ifs at ha hb
        simp only [Option.some.injEq] at ha hb
        have h := ha.trans hb.symm; simp only [Prod.mk.injEq] at h; exact hab h.2.2.1
    · simp only [List.mem_flatMap, List.mem_filterMap] at hxa hxb
      rcases hxa with ⟨_, _, _, _, _, _, ha⟩; rcases hxb with ⟨_, _, _, _, _, _, hb⟩
      split_ifs at ha hb
      simp only [Option.some.injEq] at ha hb
      have h := ha.trans hb.symm; simp only [Prod.mk.injEq] at h; exact hab h.2.1
  · simp only [List.mem_flatMap, List.mem_filterMap] at hxa hxb
    rcases hxa with ⟨_, _, _, _, _, _, _, _, ha⟩; rcases hxb with ⟨_, _, _, _, _, _, _, _, hb⟩
    split_ifs at ha hb
    simp only [Option.some.injEq] at ha hb
    have h := ha.trans hb.symm; simp only [Prod.mk.injEq] at h; exact hab h.1

-- Given `checkSmallReach n = true` (and `2 <= n`), `a n = smallCount n`!
private lemma a_eq_smallCount {n : ℕ} (hn : 2 ≤ n) (hreach : checkSmallReach n = true) :
    a n = smallCount n := by
  have hnf : nextTF n = nextT n := funext (nextTF_eq n)
  have hall_per7 : ∀ t, IsTupCyc n t → isPerLe7B n t = true := by
    intro t hc
    rcases hc with ⟨hv, p, hp, hcyc, hall⟩
    have hper : ∀ q, (nextT n)^[q * p] t = t := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [show (q + 1) * p = p + q * p by ring, Function.iterate_add_apply, ih, hcyc]
    set s := (nextT n)^[9 * p - 9] t
    have hs_cyc : IsTupCyc n s := isTupCyc_iter ⟨hv, p, hp, hcyc, hall⟩ (9 * p - 9)
    have hs_mem : s ∈ allValidTups n := mem_allValidTups.mpr hs_cyc.1
    have h9 : (nextT n)^[9] s = t := by
      rw [← Function.iterate_add_apply, show 9 + (9 * p - 9) = 9 * p by omega, hper 9]
    have h1 := List.all_eq_true.mp hreach s hs_mem
    have h9v := allStepsValid9_of_cyc hs_cyc
    simp only [h9v, Bool.not_true, Bool.false_or, hnf, h9] at h1
    exact h1
  -- Every `t` with `isPerLe7B n t = true` has a UNIQUE lex-min in its orbit (period <= 7)!
  have hlex_min : ∀ t, IsTupCyc n t →
      ∃ r, isLexRep7B n r = true ∧ ∃ j, (nextT n)^[j] t = r := by
    intro t hc
    have ⟨_, p, hp1, hp7, hcyc⟩ := isPerLe7B_sound (hall_per7 t hc)
    -- Pick minimum among `{(nextT n)^[j] t | j < 7}` under total order `tupLe`!
    have hmin_fin : ∀ (k : ℕ), ∃ m ≤ k, ∀ j ≤ k,
        tupLe ((nextT n)^[m] t) ((nextT n)^[j] t) = true := by
      intro k
      induction k with
      | zero =>
        refine ⟨0, le_rfl, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact tupLe_refl _
      | succ k ih =>
        obtain ⟨m, hm, hle⟩ := ih
        rcases tupLe_total ((nextT n)^[m] t) ((nextT n)^[k + 1] t) with h | h
        · refine ⟨m, by omega, fun j hj => ?_⟩
          by_cases hjk : j = k + 1
          · subst hjk; exact h
          · exact hle j (by omega)
        · refine ⟨k + 1, le_rfl, fun j hj => ?_⟩
          by_cases hjk : j = k + 1
          · subst hjk; exact tupLe_refl _
          · exact tupLe_trans h (hle j (by omega))
    obtain ⟨m, _, hmle⟩ := hmin_fin 6
    set r := (nextT n)^[m] t
    have hrc : IsTupCyc n r := isTupCyc_iter hc m
    have hmod_orb : ∀ j, ∃ i ≤ 6, (nextT n)^[j] r = (nextT n)^[i] t := by
      intro j
      have hper : ∀ q s, (nextT n)^[q * p + s] t = (nextT n)^[s] t := by
        intro q s
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * p + s = p + (q * p + s) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
      refine ⟨(j + m) % p, by have : (j + m) % p < p := Nat.mod_lt _ (by omega); omega, ?_⟩
      rw [← Function.iterate_add_apply]
      have := hper ((j + m) / p) ((j + m) % p); rwa [Nat.div_add_mod'] at this
    have hr_le : ∀ j, tupLe r ((nextT n)^[j] r) = true := by
      intro j; obtain ⟨i, hi, heq⟩ := hmod_orb j; rw [heq]; exact hmle i hi
    have hr1 : tupLe r (nextT n r) = true := by simpa [Function.iterate_one] using hr_le 1
    refine ⟨r, ?_, m, rfl⟩
    unfold isLexRep7B
    simp only [hnf, hall_per7 r hrc, hr1, hr_le 2, hr_le 3, hr_le 4, hr_le 5, hr_le 6, Bool.and_self]
  have hr_per7 : ∀ r, isLexRep7B n r = true → isPerLe7B n r = true := by
    intro r hr; unfold isLexRep7B at hr; simp only [Bool.and_eq_true] at hr; exact hr.1.1.1.1.1.1
  -- Bijection between `{r | isLexRep7B n r = true}` and `{x | IsRep n x}`!
  -- Map each `r` (lex rep of a cycle) to `min_{j < 7} kapVal n ((nextT n)^[j] r)`!
  let orbMinVal : Tup → ℕ := fun r =>
    min (kapVal n r) (min (kapVal n (nextT n r)) (min (kapVal n ((nextT n)^[2] r))
      (min (kapVal n ((nextT n)^[3] r)) (min (kapVal n ((nextT n)^[4] r))
        (min (kapVal n ((nextT n)^[5] r)) (kapVal n ((nextT n)^[6] r)))))))
  have horbMin_prop : ∀ r, isLexRep7B n r = true →
      IsRep n (orbMinVal r) ∧ ∃ j ≤ 6, orbMinVal r = kapVal n ((nextT n)^[j] r) := by
    intro r hr
    have ⟨hrc, p, hp1, hp7, hcyc⟩ := isPerLe7B_sound (hr_per7 r hr)
    have hex : ∃ j ≤ 6, orbMinVal r = kapVal n ((nextT n)^[j] r) := by
      dsimp only [orbMinVal]
      rcases min_choice (kapVal n r) _ with h | h
      · exact ⟨0, by omega, h⟩
      · rw [h]; rcases min_choice (kapVal n (nextT n r)) _ with h | h
        · exact ⟨1, by omega, h⟩
        · rw [h]; rcases min_choice (kapVal n ((nextT n)^[2] r)) _ with h | h
          · exact ⟨2, by omega, h⟩
          · rw [h]; rcases min_choice (kapVal n ((nextT n)^[3] r)) _ with h | h
            · exact ⟨3, by omega, h⟩
            · rw [h]; rcases min_choice (kapVal n ((nextT n)^[4] r)) _ with h | h
              · exact ⟨4, by omega, h⟩
              · rw [h]; rcases min_choice (kapVal n ((nextT n)^[5] r)) _ with h | h
                · exact ⟨5, by omega, h⟩
                · exact ⟨6, by omega, h⟩
    obtain ⟨j0, hj0, hmin_eq⟩ := hex
    have hle6 : ∀ i ≤ 6, orbMinVal r ≤ kapVal n ((nextT n)^[i] r) := by
      intro i hi
      dsimp only [orbMinVal]
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Function.iterate_zero_apply]; omega
      · simp only [Function.iterate_one]; omega
      · omega
      · omega
      · omega
      · omega
      · omega
    have hper : ∀ q s, (nextT n)^[q * p + s] r = (nextT n)^[s] r := by
      intro q s
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * p + s = p + (q * p + s) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
    refine ⟨(isRep_iff_tupCyc hn).mpr ⟨(nextT n)^[j0] r, isTupCyc_iter hrc j0, hmin_eq.symm, ?_⟩,
      j0, hj0, hmin_eq⟩
    intro k
    rw [← hmin_eq, ← Function.iterate_add_apply]
    have hmod : (nextT n)^[(k + j0) % p] r = (nextT n)^[k + j0] r := by
      have := hper ((k + j0) / p) ((k + j0) % p); rw [Nat.div_add_mod'] at this; exact this.symm
    rw [← hmod]
    exact hle6 ((k + j0) % p) (by have : (k + j0) % p < p := Nat.mod_lt _ (by omega); omega)
  have hlex_orb_le : ∀ r, isLexRep7B n r = true → ∀ j, tupLe r ((nextT n)^[j] r) = true := by
    intro r hr j
    unfold isLexRep7B at hr
    simp only [hnf, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨⟨⟨⟨⟨hr7, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have ⟨_, p, hp1, hp7, hcyc⟩ := isPerLe7B_sound hr7
    have hper : ∀ q s, (nextT n)^[q * p + s] r = (nextT n)^[s] r := by
      intro q s
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * p + s = p + (q * p + s) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
    have hmod : (nextT n)^[j % p] r = (nextT n)^[j] r := by
      have := hper (j / p) (j % p); rw [Nat.div_add_mod'] at this; exact this.symm
    rw [← hmod]
    have hlt : j % p ≤ 6 := by have : j % p < p := Nat.mod_lt _ (by omega); omega
    rcases hjm : j % p with _ | _ | _ | _ | _ | _ | _ | _
    · exact tupLe_refl r
    · simpa [Function.iterate_one] using h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · omega
  -- Establish `Set.ncard` equality via `Set.ncard_congr`!
  have hS_eq : {r : Tup | isLexRep7B n r = true} =
      (((allValidTups n).filter (isLexRep7B n)).toFinset : Set Tup) := by
    ext r
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Set.mem_ofPred_eq, mem_allValidTups]
    exact ⟨fun hr => ⟨(isPerLe7B_sound (hr_per7 r hr)).1.1, hr⟩, And.right⟩
  have hcard : ({r : Tup | isLexRep7B n r = true}).ncard = smallCount n := by
    rw [hS_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((allValidTups_nodup n).filter _)]
    rfl
  rw [← hcard]
  unfold a
  symm
  refine Set.ncard_congr (fun r _ => orbMinVal r) (fun r hr => (horbMin_prop r hr).1) ?_ ?_
  · -- Injectivity: if `orbMinVal r1 = orbMinVal r2`, then `r1` and `r2` are on the same cycle, so `r1 = r2`!
    intro r1 r2 hr1 hr2 heq
    obtain ⟨_, j1, _, h1⟩ := horbMin_prop r1 hr1
    obtain ⟨_, j2, _, h2⟩ := horbMin_prop r2 hr2
    have hr1c := (isPerLe7B_sound (hr_per7 r1 hr1)).1
    have hr2c := (isPerLe7B_sound (hr_per7 r2 hr2)).1
    have hkeq : (nextT n)^[j1] r1 = (nextT n)^[j2] r2 :=
      kapVal_inj (isTupCyc_iter hr1c j1).1 (isTupCyc_iter hr2c j2).1 (by rw [← h1, ← h2, heq])
    -- Since `(nextT n)^[j1] r1 = (nextT n)^[j2] r2`, `r2` is in the forward orbit of `r1` and vice versa!
    rcases hr1c with ⟨_, p1, hp1, hcyc1, _⟩
    rcases hr2c with ⟨_, p2, hp2, hcyc2, _⟩
    have hper1 : ∀ q, (nextT n)^[q * p1] r1 = r1 := by
      intro q; induction q with | zero => simp | succ q ih =>
        rw [show (q + 1) * p1 = p1 + q * p1 by ring, Function.iterate_add_apply, ih, hcyc1]
    have hper2 : ∀ q, (nextT n)^[q * p2] r2 = r2 := by
      intro q; induction q with | zero => simp | succ q ih =>
        rw [show (q + 1) * p2 = p2 + q * p2 by ring, Function.iterate_add_apply, ih, hcyc2]
    have hr1_in_r2 : ∃ k, (nextT n)^[k] r2 = r1 := by
      set q := j1 / p1 + 1
      have hq : j1 ≤ q * p1 := by
        have := Nat.lt_div_mul_add (a := j1) (b := p1) (by omega); dsimp only [q]; nlinarith
      refine ⟨(q * p1 - j1) + j2, ?_⟩
      rw [Function.iterate_add_apply, ← hkeq, ← Function.iterate_add_apply,
        show q * p1 - j1 + j1 = q * p1 by omega, hper1 q]
    have hr2_in_r1 : ∃ k, (nextT n)^[k] r1 = r2 := by
      set q := j2 / p2 + 1
      have hq : j2 ≤ q * p2 := by
        have := Nat.lt_div_mul_add (a := j2) (b := p2) (by omega); dsimp only [q]; nlinarith
      refine ⟨(q * p2 - j2) + j1, ?_⟩
      rw [Function.iterate_add_apply, hkeq, ← Function.iterate_add_apply,
        show q * p2 - j2 + j2 = q * p2 by omega, hper2 q]
    obtain ⟨k1, hk1⟩ := hr2_in_r1
    obtain ⟨k2, hk2⟩ := hr1_in_r2
    exact tupLe_antisymm (hk1 ▸ hlex_orb_le r1 hr1 k1) (hk2 ▸ hlex_orb_le r2 hr2 k2)
  · -- Surjectivity: every `x` with `IsRep n x` equals `orbMinVal r` for its cycle's lex rep `r`!
    intro x hx
    obtain ⟨t, htc, rfl, hmin⟩ := (isRep_iff_tupCyc hn).mp hx
    obtain ⟨r, hr, j, hj⟩ := hlex_min t htc
    refine ⟨r, hr, ?_⟩
    obtain ⟨_, j0, _, hmin_r⟩ := horbMin_prop r hr
    -- `kapVal n t` is the min over the orbit, and `orbMinVal r` is ALSO the min over the SAME orbit!
    have hle1 : kapVal n t ≤ orbMinVal r := by
      rw [hmin_r, ← hj, ← Function.iterate_add_apply]; exact hmin (j0 + j)
    have hrc := (isPerLe7B_sound (hr_per7 r hr)).1
    rcases htc with ⟨_, p, hp, hcyc, _⟩
    have hper : ∀ q, (nextT n)^[q * p] t = t := by
      intro q; induction q with | zero => simp | succ q ih =>
        rw [show (q + 1) * p = p + q * p by ring, Function.iterate_add_apply, ih, hcyc]
    set q := j / p + 1
    have hq : j ≤ q * p := by
      have := Nat.lt_div_mul_add (a := j) (b := p) (by omega); dsimp only [q]; nlinarith
    have ht_from_r : (nextT n)^[q * p - j] r = t := by
      rw [← hj, ← Function.iterate_add_apply, show q * p - j + j = q * p by omega, hper q]
    have hr_rep := (horbMin_prop r hr).1
    have hle2 : orbMinVal r ≤ kapVal n t := by
      rw [← ht_from_r]
      obtain ⟨s, hsc, hs_eq, hs_min⟩ := (isRep_iff_tupCyc hn).mp hr_rep
      have hsr : s = (nextT n)^[j0] r :=
        kapVal_inj hsc.1 (isTupCyc_iter hrc j0).1 (hs_eq.trans hmin_r)
      -- Wait: `orbMinVal r <= kapVal n ((nextT n)^[k] r)` for all `k` directly from `horbMin_prop`!
      rcases hrc with ⟨_, pr, hpr, hcycr, _⟩
      have hperr : ∀ qr, (nextT n)^[qr * pr] r = r := by
        intro qr; induction qr with | zero => simp | succ qr ih =>
          rw [show (qr + 1) * pr = pr + qr * pr by ring, Function.iterate_add_apply, ih, hcycr]
      set qr := j0 / pr + 1
      have hqr : j0 ≤ qr * pr := by
        have := Nat.lt_div_mul_add (a := j0) (b := pr) (by omega); dsimp only [qr]; nlinarith
      have h1 := hs_min ((q * p - j) + (qr * pr - j0))
      rw [hs_eq] at h1
      have h2 : (nextT n)^[(q * p - j) + (qr * pr - j0)] s = (nextT n)^[q * p - j] r := by
        rw [hsr, ← Function.iterate_add_apply,
          show q * p - j + (qr * pr - j0) + j0 = (q * p - j) + qr * pr by omega,
          Function.iterate_add_apply, hperr qr]
      rwa [h2] at h1
    omega

private lemma a_2 : a 2 = 0 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_3 : a 3 = 1 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_4 : a 4 = 1 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_5 : a 5 = 2 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_6 : a 6 = 4 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_7 : a 7 = 1 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel
private lemma a_8 : a 8 = 5 := by rw [a_eq_smallCount (by omega) (by decide +kernel)]; decide +kernel

/-! ### Section 6: Exact partition count for `n >= 9` and `PowerSeries ℤ` identity -/

private def CanonRep (n : ℕ) (t : Tup) : Prop :=
  let (t5, t4, t3, t2, t1) := t
  let k := tupSum t
  let D := n - 2 * k
  (2 * k ≤ n ∧ 1 ≤ t5 ∧ 1 ≤ t3 ∧ t3 ≤ t1 ∧ t4 = D ∧ t2 = D) ∨
  (n % 2 = 0 ∧ 2 * k = n ∧ t5 = 0 ∧ t4 = 1 ∧ t2 = 1 ∧ t3 + 1 ≤ t1) ∨
  (t5 = 0 ∧ t1 = 0 ∧ t4 = t2 ∧ 5 * t4 + 3 * t3 = n ∧ 1 ≤ t4 + t3) ∨
  (n % 2 = 1 ∧ 9 ≤ n ∧ t = (0, 2, 0, 0, n / 2 - 2))

private lemma a_eq_canonRep_ncard {n : ℕ} (hn : 9 ≤ n) :
    a n = {r : Tup | CanonRep n r}.ncard := by
  let repVal : Tup → ℕ := fun r => min (kapVal n r) (kapVal n (nextT n r))
  have hcr_known : ∀ r, CanonRep n r → KnownCyc n r := by
    rintro ⟨t5, t4, t3, t2, t1⟩ hr
    rcases hr with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3, by omega, h5, h6⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, by omega, h4, h5⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl h3⟩))
  have hknown_cr : ∀ t, KnownCyc n t → CanonRep n t ∨ CanonRep n (nextT n t) := by
    rintro ⟨t5, t4, t3, t2, t1⟩ ht
    rcases ht with ⟨h2k, h5, h3, h1, ht4, ht2⟩ | ⟨hev, h2k, h5, h1, ht4, ht2⟩ |
        ⟨h5, h1, h42, h53, hpos⟩ | ⟨hodd, _, h4⟩
    · by_cases hle : t3 ≤ t1
      · left; exact Or.inl ⟨h2k, h5, h3, hle, ht4, ht2⟩
      · right
        set D := n - 2 * tupSum (t5, t4, t3, t2, t1)
        have hD : 2 * (t5 + D + t3 + D + t1) + D = n := by
          simp only [D, tupSum] at h2k ht4 ht2 ⊢; omega
        rw [ht4, ht2, nextT_F1 h5 h3 h1 hD]
        left; dsimp only [tupSum] at *; omega
    · subst h5; subst ht4; subst ht2
      by_cases hle : t3 + 1 ≤ t1
      · left; exact Or.inr (Or.inl ⟨hev, h2k, rfl, rfl, rfl, hle⟩)
      · right
        have h2 : 2 * (1 + t3 + 1 + t1) = n := by simpa [tupSum] using h2k
        rw [nextT_F2 h1 h2]
        right; left; dsimp only [tupSum] at *; omega
    · left; exact Or.inr (Or.inr (Or.inl ⟨h5, h1, h42, h53, hpos⟩))
    · rcases h4 with h | h
      · left; exact Or.inr (Or.inr (Or.inr ⟨hodd, hn, h⟩))
      · right; rw [h, nextT_F4b hodd hn]
        exact Or.inr (Or.inr (Or.inr ⟨hodd, hn, rfl⟩))
  have hcr_uniq : ∀ r, CanonRep n r → CanonRep n (nextT n r) → nextT n r = r := by
    rintro ⟨t5, t4, t3, t2, t1⟩ hr1 hr2
    rcases hr1 with ⟨h2k, h5, h3, hle, ht4, ht2⟩ | ⟨hev, h2k, h5, ht4, ht2, hle⟩ |
        ⟨h5, h1, h42, h53, hpos⟩ | ⟨hodd, _, h4⟩
    · set D := n - 2 * tupSum (t5, t4, t3, t2, t1)
      have hD : 2 * (t5 + D + t3 + D + t1) + D = n := by
        simp only [D, tupSum] at h2k ht4 ht2 ⊢; omega
      have ht4' : t4 = D := ht4
      have ht2' : t2 = D := ht2
      rw [ht4', ht2'] at hr2 ⊢
      rw [nextT_F1 h5 h3 (by omega) hD] at hr2 ⊢
      rcases hr2 with ⟨_, _, _, hle2, _, _⟩ | ⟨_, _, h0, _, _, _⟩ |
          ⟨h0, _, _, _, _⟩ | ⟨_, _, h0⟩
      · have : t1 = t3 := by omega
        subst this; rfl
      · omega
      · omega
      · simp at h0; omega
    · subst h5; subst ht4; subst ht2
      have h2 : 2 * (1 + t3 + 1 + t1) = n := by simpa [tupSum] using h2k
      rw [nextT_F2 (by omega) h2] at hr2 ⊢
      rcases hr2 with ⟨_, h0, _, _, _, _⟩ | ⟨_, _, _, _, _, hle2⟩ |
          ⟨_, h0, _, _, _⟩ | ⟨hodd, _, _⟩
      · omega
      · have : t1 = t3 + 1 := by omega
        subst this; simp
      · omega
      · omega
    · subst h5; subst h1; subst h42; exact nextT_F3 hpos h53
    · rw [h4, nextT_F4a hodd hn] at hr2 ⊢
      rcases hr2 with ⟨_, _, _, hle, ht4, ht2⟩ | ⟨hev, _, _, _, _, _⟩ |
          ⟨h0, _, _, _, _⟩ | ⟨_, _, h0⟩
      · dsimp only [tupSum] at ht4 ht2; omega
      · omega
      · omega
      · simp at h0
  have hrep_prop : ∀ r, CanonRep n r → IsRep n (repVal r) := by
    intro r hr
    have hk := hcr_known r hr
    have ⟨hk1, hk2⟩ := knownCyc_next_and_inv hn hk
    have hiter_two : ∀ j, (nextT n)^[j] r = r ∨ (nextT n)^[j] r = nextT n r := by
      intro j
      induction j with
      | zero => left; rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, hk2]
    rcases min_choice (kapVal n r) (kapVal n (nextT n r)) with h | h
    · refine (isRep_iff_tupCyc (by omega)).mpr ⟨r, knownCyc_isTupCyc hn hk, h.symm, fun j => ?_⟩
      rw [← h]
      rcases hiter_two j with hj | hj <;> rw [hj]
      · exact min_le_left _ _
      · exact min_le_right _ _
    · refine (isRep_iff_tupCyc (by omega)).mpr ⟨nextT n r, knownCyc_isTupCyc hn hk1, h.symm, fun j => ?_⟩
      rw [← h, ← Function.iterate_succ_apply]
      rcases hiter_two (j + 1) with hj | hj <;> rw [hj]
      · exact min_le_left _ _
      · exact min_le_right _ _
  unfold a
  symm
  refine Set.ncard_congr (fun r _ => repVal r) hrep_prop ?_ ?_
  · intro r1 r2 hr1 hr2 heq
    simp only [Set.mem_ofPred_eq] at hr1 hr2
    dsimp only [repVal] at heq
    have hk1 := hcr_known r1 hr1; have hk2 := hcr_known r2 hr2
    have ⟨hk1', hinv1⟩ := knownCyc_next_and_inv hn hk1
    have ⟨hk2', hinv2⟩ := knownCyc_next_and_inv hn hk2
    have hv1 := knownCyc_valid hn hk1; have hv1' := knownCyc_valid hn hk1'
    have hv2 := knownCyc_valid hn hk2; have hv2' := knownCyc_valid hn hk2'
    rcases min_choice (kapVal n r1) (kapVal n (nextT n r1)) with h1 | h1 <;>
      rcases min_choice (kapVal n r2) (kapVal n (nextT n r2)) with h2 | h2
    · exact kapVal_inj hv1 hv2 (h1.symm.trans (heq.trans h2))
    · have h := kapVal_inj hv1 hv2' (h1.symm.trans (heq.trans h2))
      rw [h] at hr1
      exact h.trans (hcr_uniq r2 hr2 hr1)
    · have h := kapVal_inj hv1' hv2 (h1.symm.trans (heq.trans h2))
      rw [← h] at hr2
      exact (hcr_uniq r1 hr1 hr2).symm.trans h
    · have h := kapVal_inj hv1' hv2' (h1.symm.trans (heq.trans h2))
      have := congrArg (nextT n) h
      rwa [hinv1, hinv2] at this
  · intro x hx
    obtain ⟨t, htc, rfl, hmin⟩ := (isRep_iff_tupCyc (by omega)).mp hx
    have hkt := isTupCyc_implies_knownCyc hn htc
    have ⟨_, hinv⟩ := knownCyc_next_and_inv hn hkt
    rcases hknown_cr t hkt with hcr | hcr
    · refine ⟨t, hcr, ?_⟩
      dsimp only [repVal]
      exact min_eq_left (by simpa [Function.iterate_one] using hmin 1)
    · refine ⟨nextT n t, hcr, ?_⟩
      dsimp only [repVal]
      rw [hinv]
      exact min_eq_right (by simpa [Function.iterate_one] using hmin 1)

-- Weighted partition counter `addWt` and its 1-step `PowerSeries ℤ` identity!
private def addWt (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / w + 1), f (n - k * w)

private lemma addWt_sub {w : ℕ} (hw : 1 ≤ w) (f : ℕ → ℕ) (n : ℕ) :
    (addWt w f n : ℤ) - (if w ≤ n then (addWt w f (n - w) : ℤ) else 0) = (f n : ℤ) := by
  by_cases hwn : w ≤ n
  · simp only [hwn, ↓reduceIte, addWt, Nat.cast_sum]
    have hdiv : n / w = (n - w) / w + 1 := by
      have := Nat.div_eq_sub_div (by omega : 0 < w) hwn; omega
    rw [hdiv, Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.sub_zero]
    have hshift : ∀ k ∈ Finset.range ((n - w) / w + 1),
        (f (n - (k + 1) * w) : ℤ) = (f (n - w - k * w) : ℤ) := by
      intro k _; congr 2; rw [show (k + 1) * w = w + k * w by ring, Nat.sub_add_eq]
    rw [Finset.sum_congr rfl hshift]
    ring
  · simp only [hwn, ↓reduceIte, sub_zero, addWt]
    have hdiv : n / w = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private lemma mk_addWt_mul {w : ℕ} (hw : 1 ≤ w) (f : ℕ → ℕ) :
    mk (fun n => (addWt w f n : ℤ)) * (1 - X ^ w : ℤ⟦X⟧) = mk (fun n => (f n : ℤ)) := by
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow']
  exact addWt_sub hw f n

private def g0 (n : ℕ) : ℕ := if n = 0 then 1 else 0
private def g6 (n : ℕ) : ℕ := if n = 6 then 1 else 0
private def g9 (n : ℕ) : ℕ := if n = 9 then 1 else 0

private def f1 : ℕ → ℕ := addWt 5 (addWt 4 (addWt 2 (addWt 2 g6)))
private def f2 : ℕ → ℕ := addWt 4 (addWt 2 g6)
private def f3 : ℕ → ℕ := addWt 5 (addWt 3 g0)
private def f4 : ℕ → ℕ := addWt 2 g9

private lemma mk_g0 : mk (fun n => (g0 n : ℤ)) = (1 : ℤ⟦X⟧) := by
  ext n; simp [g0, coeff_one]

private lemma mk_g6 : mk (fun n => (g6 n : ℤ)) = (X ^ 6 : ℤ⟦X⟧) := by
  ext n; simp [g6, coeff_X_pow]

private lemma mk_g9 : mk (fun n => (g9 n : ℤ)) = (X ^ 9 : ℤ⟦X⟧) := by
  ext n; simp [g9, coeff_X_pow]

private lemma mk_f1_mul :
    mk (fun n => (f1 n : ℤ)) * ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) * (1 - X ^ 5) : ℤ⟦X⟧) = X ^ 6 := by
  have h1 := mk_addWt_mul (w := 5) (by omega) (addWt 4 (addWt 2 (addWt 2 g6)))
  have h2 := mk_addWt_mul (w := 4) (by omega) (addWt 2 (addWt 2 g6))
  have h3 := mk_addWt_mul (w := 2) (by omega) (addWt 2 g6)
  have h4 := mk_addWt_mul (w := 2) (by omega) g6
  unfold f1
  calc
    mk (fun n => (addWt 5 (addWt 4 (addWt 2 (addWt 2 g6))) n : ℤ)) *
        ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) * (1 - X ^ 5))
      = (mk (fun n => (addWt 5 (addWt 4 (addWt 2 (addWt 2 g6))) n : ℤ)) * (1 - X ^ 5)) *
          (1 - X ^ 4) * (1 - X ^ 2) * (1 - X ^ 2) := by ring
    _ = (mk (fun n => (addWt 4 (addWt 2 (addWt 2 g6)) n : ℤ)) * (1 - X ^ 4)) *
          (1 - X ^ 2) * (1 - X ^ 2) := by rw [h1]
    _ = (mk (fun n => (addWt 2 (addWt 2 g6) n : ℤ)) * (1 - X ^ 2)) * (1 - X ^ 2) := by rw [h2]
    _ = mk (fun n => (addWt 2 g6 n : ℤ)) * (1 - X ^ 2) := by rw [h3]
    _ = mk (fun n => (g6 n : ℤ)) := h4
    _ = X ^ 6 := mk_g6

private lemma mk_f2_mul :
    mk (fun n => (f2 n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 4) : ℤ⟦X⟧) = X ^ 6 := by
  have h1 := mk_addWt_mul (w := 4) (by omega) (addWt 2 g6)
  have h2 := mk_addWt_mul (w := 2) (by omega) g6
  unfold f2
  calc
    mk (fun n => (addWt 4 (addWt 2 g6) n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 4))
      = (mk (fun n => (addWt 4 (addWt 2 g6) n : ℤ)) * (1 - X ^ 4)) * (1 - X ^ 2) := by ring
    _ = mk (fun n => (addWt 2 g6 n : ℤ)) * (1 - X ^ 2) := by rw [h1]
    _ = mk (fun n => (g6 n : ℤ)) := h2
    _ = X ^ 6 := mk_g6

private lemma mk_f3_mul :
    mk (fun n => (f3 n : ℤ)) * ((1 - X ^ 3) * (1 - X ^ 5) : ℤ⟦X⟧) = 1 := by
  have h1 := mk_addWt_mul (w := 5) (by omega) (addWt 3 g0)
  have h2 := mk_addWt_mul (w := 3) (by omega) g0
  unfold f3
  calc
    mk (fun n => (addWt 5 (addWt 3 g0) n : ℤ)) * ((1 - X ^ 3) * (1 - X ^ 5))
      = (mk (fun n => (addWt 5 (addWt 3 g0) n : ℤ)) * (1 - X ^ 5)) * (1 - X ^ 3) := by ring
    _ = mk (fun n => (addWt 3 g0 n : ℤ)) * (1 - X ^ 3) := by rw [h1]
    _ = mk (fun n => (g0 n : ℤ)) := h2
    _ = 1 := mk_g0

private lemma mk_f4_mul :
    mk (fun n => (f4 n : ℤ)) * (1 - X ^ 2 : ℤ⟦X⟧) = X ^ 9 := by
  unfold f4; rw [mk_addWt_mul (w := 2) (by omega) g9, mk_g9]

-- Exact cardinality of the 4 disjoint parts of `CanonRep n`!
private lemma addWt_eq_card_sigma {w : ℕ} (_hw : 1 ≤ w) {α : Type*} (P : ℕ → Finset α)
    (f : ℕ → ℕ) (hf : ∀ m, (P m).card = f m) (n : ℕ) :
    ((Finset.range (n / w + 1)).sigma (fun k => P (n - k * w))).card = addWt w f n := by
  rw [Finset.card_sigma]; unfold addWt
  exact Finset.sum_congr rfl fun k _ => hf (n - k * w)

private lemma canonRep_card_parts {n : ℕ} (hn : 9 ≤ n) :
    {r : Tup | CanonRep n r}.ncard = f1 n + f2 n + f3 n + f4 n := by
  let S1 : Set Tup := {t | 2 * tupSum t ≤ n ∧ 1 ≤ t.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2.2 ∧
    t.2.1 = n - 2 * tupSum t ∧ t.2.2.2.1 = n - 2 * tupSum t}
  let S2 : Set Tup := {t | n % 2 = 0 ∧ 2 * tupSum t = n ∧ t.1 = 0 ∧ t.2.1 = 1 ∧
    t.2.2.2.1 = 1 ∧ t.2.2.1 + 1 ≤ t.2.2.2.2}
  let S3 : Set Tup := {t | t.1 = 0 ∧ t.2.2.2.2 = 0 ∧ t.2.1 = t.2.2.2.1 ∧
    5 * t.2.1 + 3 * t.2.2.1 = n ∧ 1 ≤ t.2.1 + t.2.2.1}
  let S4 : Set Tup := {t | n % 2 = 1 ∧ 9 ≤ n ∧ t = (0, 2, 0, 0, n / 2 - 2)}
  have hunion : {r : Tup | CanonRep n r} = ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    ext ⟨t5, t4, t3, t2, t1⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, CanonRep, S1, S2, S3, S4]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  -- Count each of S1, S2, S3, S4 via explicit finite sets!
  have hcard1 : S1.Finite ∧ S1.ncard = f1 n := by
    -- Bijection with `{(D, v, w, u) : 5*D + 4*v + 2*w + 2*u + 6 = n}`!
    let F0 (m : ℕ) : Finset Unit := if m = 6 then {()} else ∅
    have hF0 : ∀ m, (F0 m).card = g6 m := fun m => by dsimp only [F0, g6]; split_ifs <;> simp
    let F1 (m : ℕ) := (Finset.range (m / 2 + 1)).sigma fun u => F0 (m - u * 2)
    have hF1 : ∀ m, (F1 m).card = addWt 2 g6 m := fun m => addWt_eq_card_sigma (by omega) F0 g6 hF0 m
    let F2 (m : ℕ) := (Finset.range (m / 2 + 1)).sigma fun w => F1 (m - w * 2)
    have hF2 : ∀ m, (F2 m).card = addWt 2 (addWt 2 g6) m := fun m =>
      addWt_eq_card_sigma (by omega) F1 (addWt 2 g6) hF1 m
    let F3 (m : ℕ) := (Finset.range (m / 4 + 1)).sigma fun v => F2 (m - v * 4)
    have hF3 : ∀ m, (F3 m).card = addWt 4 (addWt 2 (addWt 2 g6)) m := fun m =>
      addWt_eq_card_sigma (by omega) F2 _ hF2 m
    let F4 := (Finset.range (n / 5 + 1)).sigma fun D => F3 (n - D * 5)
    have hF4 : F4.card = f1 n := addWt_eq_card_sigma (by omega) F3 _ hF3 n
    let phi : (Σ D : ℕ, Σ v : ℕ, Σ w : ℕ, Σ u : ℕ, Unit) → Tup :=
      fun ⟨D, v, w, u, _⟩ => (u + 1, D, v + 1, D, v + w + 1)
    have hmem : ∀ z, z ∈ F4 ↔ 5 * z.1 + 4 * z.2.1 + 2 * z.2.2.1 + 2 * z.2.2.2.1 + 6 = n := by
      rintro ⟨D, v, w, u, ⟨⟩⟩
      simp only [F4, F3, F2, F1, F0, Finset.mem_sigma, Finset.mem_range]
      constructor
      · rintro ⟨hD, hv, hw, hu, h6⟩
        by_cases heq : n - D * 5 - v * 4 - w * 2 - u * 2 = 6
        · have h1 : D * 5 ≤ n := by omega
          have h2 : v * 4 ≤ n - D * 5 := by omega
          have h3 : w * 2 ≤ n - D * 5 - v * 4 := by omega
          have h4 : u * 2 ≤ n - D * 5 - v * 4 - w * 2 := by omega
          omega
        · simp [heq] at h6
      · intro heq
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        have : n - D * 5 - v * 4 - w * 2 - u * 2 = 6 := by omega
        simp [this]
    have hS1_eq : S1 = (F4.image phi : Set Tup) := by
      ext ⟨t5, t4, t3, t2, t1⟩
      simp only [Finset.mem_coe, Finset.mem_image, hmem, Set.mem_ofPred_eq, S1, phi]
      constructor
      · rintro ⟨h2k, h5, h3, h31, ht4, ht2⟩
        refine ⟨⟨t4, t3 - 1, t1 - t3, t5 - 1, ()⟩, ?_, ?_⟩
        · dsimp only [tupSum] at *; omega
        · simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega, by omega⟩
      · rintro ⟨⟨D, v, w, u, ⟨⟩⟩, heq, hmk⟩
        simp only [Prod.mk.injEq] at hmk
        rcases hmk with ⟨rfl, rfl, rfl, rfl, rfl⟩
        dsimp only [tupSum] at *; omega
    rw [hS1_eq]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, hF4]
    rintro ⟨D1, v1, w1, u1, ⟨⟩⟩ _ ⟨D2, v2, w2, u2, ⟨⟩⟩ _ h
    simp only [phi, Prod.mk.injEq] at h
    have : D1 = D2 ∧ v1 = v2 ∧ w1 = w2 ∧ u1 = u2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hcard2 : S2.Finite ∧ S2.ncard = f2 n := by
    let F0 (m : ℕ) : Finset Unit := if m = 6 then {()} else ∅
    have hF0 : ∀ m, (F0 m).card = g6 m := fun m => by dsimp only [F0, g6]; split_ifs <;> simp
    let F1 (m : ℕ) := (Finset.range (m / 2 + 1)).sigma fun w => F0 (m - w * 2)
    have hF1 : ∀ m, (F1 m).card = addWt 2 g6 m := fun m => addWt_eq_card_sigma (by omega) F0 g6 hF0 m
    let F2 := (Finset.range (n / 4 + 1)).sigma fun v => F1 (n - v * 4)
    have hF2 : F2.card = f2 n := addWt_eq_card_sigma (by omega) F1 _ hF1 n
    let phi : (Σ v : ℕ, Σ w : ℕ, Unit) → Tup := fun ⟨v, w, _⟩ => (0, 1, v, 1, v + w + 1)
    have hmem : ∀ z, z ∈ F2 ↔ 4 * z.1 + 2 * z.2.1 + 6 = n := by
      rintro ⟨v, w, ⟨⟩⟩
      simp only [F2, F1, F0, Finset.mem_sigma, Finset.mem_range]
      constructor
      · rintro ⟨hv, hw, h6⟩
        by_cases heq : n - v * 4 - w * 2 = 6
        · have h1 : v * 4 ≤ n := by omega
          have h2 : w * 2 ≤ n - v * 4 := by omega
          omega
        · simp [heq] at h6
      · intro heq
        refine ⟨by omega, by omega, ?_⟩
        have : n - v * 4 - w * 2 = 6 := by omega
        simp [this]
    have hS2_eq : S2 = (F2.image phi : Set Tup) := by
      ext ⟨t5, t4, t3, t2, t1⟩
      simp only [Finset.mem_coe, Finset.mem_image, hmem, Set.mem_ofPred_eq, S2, phi]
      constructor
      · rintro ⟨hev, h2k, h5, ht4, ht2, h31⟩
        refine ⟨⟨t3, t1 - t3 - 1, ()⟩, ?_, ?_⟩
        · dsimp only [tupSum] at *; omega
        · simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega, by omega⟩
      · rintro ⟨⟨v, w, ⟨⟩⟩, heq, hmk⟩
        simp only [Prod.mk.injEq] at hmk
        rcases hmk with ⟨rfl, rfl, rfl, rfl, rfl⟩
        dsimp only [tupSum] at *; omega
    rw [hS2_eq]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, hF2]
    rintro ⟨v1, w1, ⟨⟩⟩ _ ⟨v2, w2, ⟨⟩⟩ _ h
    simp only [phi, Prod.mk.injEq] at h
    have : v1 = v2 ∧ w1 = w2 := by omega
    rcases this with ⟨rfl, rfl⟩; rfl
  have hcard3 : S3.Finite ∧ S3.ncard = f3 n := by
    let F0 (m : ℕ) : Finset Unit := if m = 0 then {()} else ∅
    have hF0 : ∀ m, (F0 m).card = g0 m := fun m => by dsimp only [F0, g0]; split_ifs <;> simp
    let F1 (m : ℕ) := (Finset.range (m / 3 + 1)).sigma fun b => F0 (m - b * 3)
    have hF1 : ∀ m, (F1 m).card = addWt 3 g0 m := fun m => addWt_eq_card_sigma (by omega) F0 g0 hF0 m
    let F2 := (Finset.range (n / 5 + 1)).sigma fun a => F1 (n - a * 5)
    have hF2 : F2.card = f3 n := addWt_eq_card_sigma (by omega) F1 _ hF1 n
    let phi : (Σ a : ℕ, Σ b : ℕ, Unit) → Tup := fun ⟨a, b, _⟩ => (0, a, b, a, 0)
    have hmem : ∀ z, z ∈ F2 ↔ 5 * z.1 + 3 * z.2.1 = n := by
      rintro ⟨a, b, ⟨⟩⟩
      simp only [F2, F1, F0, Finset.mem_sigma, Finset.mem_range]
      constructor
      · rintro ⟨ha, hb, h0⟩
        by_cases heq : n - a * 5 - b * 3 = 0
        · have h1 : a * 5 ≤ n := by omega
          have h2 : b * 3 ≤ n - a * 5 := by omega
          omega
        · simp [heq] at h0
      · intro heq
        refine ⟨by omega, by omega, ?_⟩
        have : n - a * 5 - b * 3 = 0 := by omega
        simp [this]
    have hS3_eq : S3 = (F2.image phi : Set Tup) := by
      ext ⟨t5, t4, t3, t2, t1⟩
      simp only [Finset.mem_coe, Finset.mem_image, hmem, Set.mem_ofPred_eq, S3, phi]
      constructor
      · rintro ⟨h5, h1, h42, h53, _⟩
        exact ⟨⟨t4, t3, ()⟩, h53, by simp [h5, h1, h42]⟩
      · rintro ⟨⟨a, b, ⟨⟩⟩, heq, hmk⟩
        simp only [Prod.mk.injEq] at hmk
        rcases hmk with ⟨rfl, rfl, rfl, rfl, rfl⟩
        dsimp only at heq; exact ⟨rfl, rfl, rfl, heq, by omega⟩
    rw [hS3_eq]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, hF2]
    rintro ⟨a1, b1, ⟨⟩⟩ _ ⟨a2, b2, ⟨⟩⟩ _ h
    simp only [phi, Prod.mk.injEq, true_and, and_true] at h
    rcases h with ⟨rfl, rfl, _⟩; rfl
  have hcard4 : S4.Finite ∧ S4.ncard = f4 n := by
    have hf4_val : f4 n = if n % 2 = 1 then 1 else 0 := by
      unfold f4 addWt g9
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hmem : (n - 9) / 2 ∈ Finset.range (n / 2 + 1) := by
          simp only [Finset.mem_range]; omega
        rw [Finset.sum_eq_single ((n - 9) / 2)]
        · have : n - (n - 9) / 2 * 2 = 9 := by omega
          simp [this]
        · intro k _ hk
          have : n - k * 2 ≠ 9 := by omega
          simp [this]
        · intro h; exact absurd hmem h
      · simp only [hodd, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k _
        have : n - k * 2 ≠ 9 := by omega
        simp [this]
    by_cases hodd : n % 2 = 1
    · have hS4 : S4 = {(0, 2, 0, 0, n / 2 - 2)} := by
        ext t; simp [S4, hodd, hn]
      rw [hS4, hf4_val]; simp [hodd]
    · have hS4 : S4 = ∅ := by
        ext t; simp [S4, hodd]
      rw [hS4, hf4_val]; simp [hodd]
  have hd12 : Disjoint S1 S2 := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h2.2.2.1 (by have := h1.2.1; omega)
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Set.disjoint_left]; intro t h12 h3
    rcases h12 with h1 | h2
    · exact absurd h3.1 (by have := h1.2.1; omega)
    · have := h2.2.2.2.2.2; have := h3.2.1; omega
  have hd1234 : Disjoint ((S1 ∪ S2) ∪ S3) S4 := by
    rw [Set.disjoint_left]; intro t h123 h4
    rcases h4 with ⟨hodd, _, rfl⟩
    rcases h123 with (h1 | h2) | h3
    · have := h1.2.1; omega
    · have := h2.1; omega
    · have := h3.2.1; dsimp only at this; omega
  rw [hunion,
    Set.ncard_union_eq hd1234 ((hcard1.1.union hcard2.1).union hcard3.1) hcard4.1,
    Set.ncard_union_eq hd123 (hcard1.1.union hcard2.1) hcard3.1,
    Set.ncard_union_eq hd12 hcard1.1 hcard2.1,
    hcard1.2, hcard2.2, hcard3.2, hcard4.2]

private lemma a_eq_sum_ge9 {n : ℕ} (hn : 9 ≤ n) :
    a n = f1 n + f2 n + f3 n + f4 n := by
  rw [a_eq_canonRep_ncard hn, canonRep_card_parts hn]

private theorem main_proof : type_of% @OMA.S_oeis_a165064.main := by
  set F1 : ℤ⟦X⟧ := mk (fun n => (f1 n : ℤ))
  set F2 : ℤ⟦X⟧ := mk (fun n => (f2 n : ℤ))
  set F3 : ℤ⟦X⟧ := mk (fun n => (f3 n : ℤ))
  set F4 : ℤ⟦X⟧ := mk (fun n => (f4 n : ℤ))
  set P : ℤ⟦X⟧ := -1 + X + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8
  have hP_coeff : ∀ n : ℕ, coeff n P =
      (if n = 0 then -1 else 0) + (if n = 1 then 1 else 0) + (if n = 4 then 1 else 0) +
      (if n = 5 then 1 else 0) + (if n = 6 then 1 else 0) + (if n = 7 then 1 else 0) +
      (if n = 8 then 1 else 0) := by
    intro n
    simp only [P, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num
  have hA : mk (fun n => (a n : ℤ)) = F1 + F2 + F3 + F4 + P := by
    ext n
    simp only [map_add, F1, F2, F3, F4, coeff_mk, hP_coeff]
    by_cases h9 : 9 ≤ n
    · have ha := a_eq_sum_ge9 h9
      have hc0 : n ≠ 0 := by omega
      have hc1 : n ≠ 1 := by omega
      have hc4 : n ≠ 4 := by omega
      have hc5 : n ≠ 5 := by omega
      have hc6 : n ≠ 6 := by omega
      have hc7 : n ≠ 7 := by omega
      have hc8 : n ≠ 8 := by omega
      simp only [hc0, hc1, hc4, hc5, hc6, hc7, hc8, ↓reduceIte, add_zero]
      exact_mod_cast ha
    · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n'
      · rw [a_zero]; decide
      · rw [a_one]; decide
      · rw [a_2]; decide
      · rw [a_3]; decide
      · rw [a_4]; decide
      · rw [a_5]; decide
      · rw [a_6]; decide
      · rw [a_7]; decide
      · rw [a_8]; decide
      · omega
  rw [hA]
  set D : ℤ⟦X⟧ := (1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) * (1 + X + X ^ 2) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4)
  have hD1 : D = ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) * (1 - X ^ 5)) * (1 + X + X ^ 2) := by
    dsimp only [D]; ring
  have hD2 : D = ((1 - X ^ 2) * (1 - X ^ 4)) * ((1 - X ^ 2) * (1 + X + X ^ 2) * (1 - X ^ 5)) := by
    dsimp only [D]; ring
  have hD3 : D = ((1 - X ^ 3) * (1 - X ^ 5)) * ((1 - X) ^ 2 * (1 + X) ^ 3 * (1 + X ^ 2)) := by
    dsimp only [D]; ring
  have hD4 : D = (1 - X ^ 2) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) *
      (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) := by
    dsimp only [D]; ring
  have e1 : F1 * D = X ^ 6 * (1 + X + X ^ 2) := by
    rw [hD1, ← mul_assoc, mk_f1_mul]
  have e2 : F2 * D = X ^ 6 * ((1 - X ^ 2) * (1 + X + X ^ 2) * (1 - X ^ 5)) := by
    rw [hD2, ← mul_assoc, mk_f2_mul]
  have e3 : F3 * D = (1 - X) ^ 2 * (1 + X) ^ 3 * (1 + X ^ 2) := by
    rw [hD3, ← mul_assoc, mk_f3_mul, one_mul]
  have e4 : F4 * D = X ^ 9 * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) *
      (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) := by
    rw [hD4, ← mul_assoc, mk_f4_mul]
  calc
    (F1 + F2 + F3 + F4 + P) * D
      = F1 * D + F2 * D + F3 * D + F4 * D + P * D := by ring
    _ = X ^ 6 * (1 + X + X ^ 2) +
        X ^ 6 * ((1 - X ^ 2) * (1 + X + X ^ 2) * (1 - X ^ 5)) +
        (1 - X) ^ 2 * (1 + X) ^ 3 * (1 + X ^ 2) +
        X ^ 9 * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) *
          (1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) +
        P * D := by rw [e1, e2, e3, e4]
    _ = X * (1 + X + 2 * X ^ 5 - 2 * X ^ 7 - 3 * X ^ 8 - 3 * X ^ 9 - X ^ 10 + 2 * X ^ 11 +
          4 * X ^ 12 + 4 * X ^ 13 + 4 * X ^ 14 + X ^ 15 - 3 * X ^ 16 - 3 * X ^ 17 -
          2 * X ^ 18 - X ^ 19 + X ^ 21 + X ^ 22) := by
        dsimp only [P, D]; ring

end OMA.P_oeis_a165064

theorem OMA.solution : type_of% @OMA.S_oeis_a165064.main :=
  OMA.P_oeis_a165064.main_proof
