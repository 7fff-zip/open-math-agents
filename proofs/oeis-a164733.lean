import OMAStatements.S_oeis_a164733

/-!
# A164733: Number of n-digit fixed points under the base-10 Kaprekar map

Proves both Wu's order-31 recurrence (for n > 33) and the degree-33 rational generating function
using Iwasaki's exact 5-class digit-difference classification T1..T5 plus T0 (n = 1, m = 0).
-/

namespace OMA.P164733

open OMA.S_oeis_a164733 PowerSeries

/-! ## Section 1: PowerSeries helpers and linear Diophantine counting sets -/

theorem coeff_mul_X_eq (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * X) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  cases n with
  | zero => simp [mul_comm]
  | succ m => rw [mul_comm, coeff_succ_X_mul]; simp

theorem coeff_mul_X_pow_eq (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ, ← mul_assoc, coeff_mul_X_eq]
      simp
    | succ m =>
      rw [pow_succ, ← mul_assoc, coeff_mul_X_eq]
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel, ih m, add_le_add_iff_right, Nat.add_sub_add_right]

theorem mk_mul_one_sub_X_pow (f : ℕ → ℤ) (k : ℕ) :
    mk f * (1 - X ^ k) = mk fun n => if k ≤ n then f n - f (n - k) else f n := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk, coeff_mul_X_pow_eq, coeff_mk]
  split_ifs <;> ring

def solSet : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | w :: ws, n =>
    (Finset.range (n + 1)).biUnion fun k =>
      if k * w ≤ n then (solSet ws (n - k * w)).image (k :: ·) else ∅

theorem mem_solSet {ws : List ℕ} (hws : ∀ w ∈ ws, 1 ≤ w) {n : ℕ} {l : List ℕ} :
    l ∈ solSet ws n ↔ l.length = ws.length ∧ (List.zipWith (· * ·) l ws).sum = n := by
  induction ws generalizing n l with
  | nil =>
    simp only [solSet, List.length_nil, List.zipWith_nil_right, List.sum_nil]
    split_ifs with h
    · subst h; simp [List.length_eq_zero_iff]
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hl
      obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
      exact fun h' => h h'.symm
  | cons w ws ih =>
    have hw : 1 ≤ w := hws w (by simp)
    have hws' : ∀ x ∈ ws, 1 ≤ x := fun x hx => hws x (by simp [hx])
    cases l with
    | nil =>
      simp only [solSet, Finset.mem_biUnion, Finset.mem_range, List.length_nil, List.length_cons]
      constructor
      · rintro ⟨k, _, hk⟩; split_ifs at hk <;> simp at hk
      · rintro ⟨h, _⟩; simp at h
    | cons k xs =>
      simp only [solSet, Finset.mem_biUnion, Finset.mem_range, List.length_cons,
        List.zipWith_cons_cons, List.sum_cons]
      constructor
      · rintro ⟨k', _, hmem⟩
        split_ifs at hmem with hk'
        · rw [Finset.mem_image] at hmem
          rcases hmem with ⟨xs', hxs', heq⟩
          injection heq with hk hxs
          subst hk; subst hxs
          rw [ih hws'] at hxs'
          exact ⟨congrArg Nat.succ hxs'.1, by omega⟩
        · simp at hmem
      · rintro ⟨hlen, hsum⟩
        have hkw : k * w ≤ n := by omega
        have hkw1 : k ≤ k * w := Nat.le_mul_of_pos_right k hw
        have hk_le : k ≤ n := by omega
        have hsub : (List.zipWith (· * ·) xs ws).sum = n - k * w := by omega
        have hxs : xs ∈ solSet ws (n - k * w) := (ih hws').mpr ⟨Nat.succ.inj hlen, hsub⟩
        refine ⟨k, Nat.lt_succ_of_le hk_le, ?_⟩
        rw [if_pos hkw, Finset.mem_image]
        exact ⟨xs, hxs, rfl⟩

theorem solSet_card_rec (w : ℕ) (hw : 1 ≤ w) (ws : List ℕ) (hws : ∀ x ∈ ws, 1 ≤ x) (n : ℕ) :
    ((solSet (w :: ws) n).card : ℤ) =
      ((solSet ws n).card : ℤ) +
        (if w ≤ n then ((solSet (w :: ws) (n - w)).card : ℤ) else 0) := by
  have hall : ∀ x ∈ w :: ws, 1 ≤ x := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact hw; exact hws x hx]
  have h0 : (solSet ws n).image (0 :: ·) =
      (solSet (w :: ws) n).filter (fun l => l.head? = some 0) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      refine ⟨(mem_solSet hall).mpr ?_, rfl⟩
      have := (mem_solSet hws).mp hxs
      simpa using this
    · rintro ⟨hl, hhead⟩
      cases l with
      | nil => simp at hhead
      | cons k xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨xs, (mem_solSet hws).mpr ?_, rfl⟩
        have := (mem_solSet hall).mp hl
        simpa using this
  have hpos : (if w ≤ n then (solSet (w :: ws) (n - w)).image
      (fun l => match l with | [] => [] | k :: xs => (k + 1) :: xs) else ∅) =
      (solSet (w :: ws) n).filter (fun l => l.head? ≠ some 0) := by
    ext l
    split_ifs with hn
    · simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨l', hl', rfl⟩
        have hmem := (mem_solSet hall).mp hl'
        cases l' with
        | nil => simp at hmem
        | cons k xs =>
          refine ⟨(mem_solSet hall).mpr ?_, by simp⟩
          simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons] at hmem ⊢
          have : (k + 1) * w = k * w + w := by ring
          exact ⟨hmem.1, by omega⟩
      · rintro ⟨hl, hhead⟩
        have hmem := (mem_solSet hall).mp hl
        cases l with
        | nil => simp at hmem
        | cons k xs =>
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
          have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hhead
          refine ⟨(k - 1) :: xs, (mem_solSet hall).mpr ?_, by simp [Nat.sub_add_cancel hk1]⟩
          simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons] at hmem ⊢
          refine ⟨hmem.1, ?_⟩
          have : k * w = (k - 1) * w + w := by
            nth_rw 1 [← Nat.sub_add_cancel hk1]; ring
          omega
    · simp only [Finset.notMem_empty, Finset.mem_filter, false_iff, not_and, not_not]
      intro hl
      have hmem := (mem_solSet hall).mp hl
      cases l with
      | nil => simp at hmem
      | cons k xs =>
        simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons] at hmem
        by_contra hk0
        simp only [List.head?_cons, Option.some.injEq] at hk0
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hkw : w ≤ k * w := Nat.le_mul_of_pos_left w hk1
        omega
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := solSet (w :: ws) n) (p := fun l => l.head? = some 0)).symm
  rw [← h0, ← hpos, Finset.card_image_of_injective _ (fun a b hab => by injection hab)] at hpart
  split_ifs at hpart with hn
  · have hinj : Function.Injective
        (fun l : List ℕ => match l with | [] => [] | k :: xs => (k + 1) :: xs) := by
      intro a b hab
      cases a with
      | nil => cases b with | nil => rfl | cons _ _ => simp at hab
      | cons k₁ xs₁ =>
        cases b with
        | nil => simp at hab
        | cons k₂ xs₂ =>
          simp only [List.cons.injEq] at hab
          rcases hab with ⟨h1, rfl⟩
          simp [Nat.add_right_cancel h1]
    rw [Finset.card_image_of_injective _ hinj] at hpart
    omega
  · simp only [Finset.card_empty, add_zero] at hpart
    omega

theorem mk_solSet (ws : List ℕ) (hws : ∀ w ∈ ws, 1 ≤ w) (b : ℕ) :
    mk (fun n => if b ≤ n then ((solSet ws (n - b)).card : ℤ) else 0) *
      (ws.map fun w => (1 - X ^ w : PowerSeries ℤ)).prod = X ^ b := by
  induction ws with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    ext n
    simp only [coeff_mk, coeff_X_pow, solSet]
    by_cases hbn : b ≤ n
    · rw [if_pos hbn]
      by_cases hnb : n = b
      · subst hnb; simp
      · have hne : n - b ≠ 0 := by omega
        rw [if_neg hne, if_neg hnb]; simp
    · rw [if_neg hbn, if_neg (by omega)]
  | cons w ws ih =>
    have hw : 1 ≤ w := hws w (by simp)
    have hws' : ∀ x ∈ ws, 1 ≤ x := fun x hx => hws x (by simp [hx])
    simp only [List.map_cons, List.prod_cons]
    have hcomm :
        (mk fun n => if b ≤ n then ((solSet (w :: ws) (n - b)).card : ℤ) else 0) *
          ((1 - X ^ w) * (ws.map fun w => (1 - X ^ w : PowerSeries ℤ)).prod) =
        ((mk fun n => if b ≤ n then ((solSet (w :: ws) (n - b)).card : ℤ) else 0) * (1 - X ^ w)) *
          (ws.map fun w => (1 - X ^ w : PowerSeries ℤ)).prod := by ring
    rw [hcomm, ← ih hws']
    congr 1
    rw [mk_mul_one_sub_X_pow]
    ext n
    simp only [coeff_mk]
    by_cases hbn : b ≤ n
    · have hrec := solSet_card_rec w hw ws hws' (n - b)
      rw [if_pos hbn]
      by_cases hwn : w ≤ n
      · rw [if_pos hwn]
        by_cases hbw : b ≤ n - w
        · rw [if_pos hbw]
          rw [if_pos (show w ≤ n - b by omega)] at hrec
          rw [show n - w - b = n - b - w by omega]; omega
        · rw [if_neg hbw]
          rw [if_neg (show ¬(w ≤ n - b) by omega)] at hrec
          omega
      · rw [if_neg hwn]
        rw [if_neg (show ¬(w ≤ n - b) by omega)] at hrec
        omega
    · rw [if_neg hbn]
      by_cases hwn : w ≤ n
      · rw [if_pos hwn, if_neg (show ¬(b ≤ n - w) by omega), if_neg hbn]; ring
      · rw [if_neg hwn, if_neg hbn]

def aT0 (n : ℕ) : ℕ := if n = 1 then 1 else 0
def aT1 (n : ℕ) : ℕ := if 3 ≤ n then (solSet [3] (n - 3)).card else 0
def aT2 (n : ℕ) : ℕ := if 4 ≤ n then (solSet [2] (n - 4)).card else 0
def aT3 (n : ℕ) : ℕ := if 9 ≤ n then (solSet [2, 9] (n - 9)).card else 0
def aT4 (n : ℕ) : ℕ := if 23 ≤ n then (solSet [9, 14] (n - 23)).card else 0
def aT5 (n : ℕ) : ℕ := if 8 ≤ n then (solSet [2, 2, 6, 9] (n - 8)).card else 0

def aTotal (n : ℕ) : ℕ := aT0 n + aT1 n + aT2 n + aT3 n + aT4 n + aT5 n

noncomputable def Q1 : PowerSeries ℤ :=
  1 - X ^ 2 + X ^ 3 - X ^ 5 - X ^ 9 + X ^ 11 - X ^ 12 + X ^ 16 - X ^ 17 + X ^ 19 + X ^ 23 - X ^ 25 + X ^ 26 - X ^ 28
noncomputable def Q2 : PowerSeries ℤ := 1 - X ^ 6 - X ^ 9 - X ^ 14 + X ^ 15 + X ^ 20 + X ^ 23 - X ^ 29
noncomputable def Q3 : PowerSeries ℤ := 1 - X ^ 6 - X ^ 14 + X ^ 20
noncomputable def Q4 : PowerSeries ℤ := 1 - X ^ 2 - X ^ 6 + X ^ 8
noncomputable def Q5 : PowerSeries ℤ := 1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12

noncomputable def D_wu : PowerSeries ℤ :=
  X ^ 31 - X ^ 29 - X ^ 25 + X ^ 23 - X ^ 22 + X ^ 20 - X ^ 17 + X ^ 16 + X ^ 15 - X ^ 14 + X ^ 11 - X ^ 9 + X ^ 8 - X ^ 6 - X ^ 2 + 1

noncomputable def N_wu : PowerSeries ℤ :=
  X * (-X ^ 32 + X ^ 31 - X ^ 29 + X ^ 28 - X ^ 27 + X ^ 26 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + X ^ 21 + X ^ 20 + 2 * X ^ 18 - X ^ 17 + X ^ 16 + 2 * X ^ 15 - 3 * X ^ 14 + 2 * X ^ 13 - X ^ 12 + X ^ 11 - X ^ 9 + 2 * X ^ 8 - X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 + 1)

theorem aTotal_gf : mk (fun n => (aTotal n : ℤ)) * D_wu = N_wu := by
  have h0 : mk (fun n => (aT0 n : ℤ)) = X := by
    ext n; simp only [coeff_mk, coeff_X, aT0]; split_ifs <;> simp
  have h1 : mk (fun n => (aT1 n : ℤ)) * (1 - X ^ 3) = X ^ 3 := by
    simpa [aT1] using mk_solSet [3] (by simp) 3
  have h2 : mk (fun n => (aT2 n : ℤ)) * (1 - X ^ 2) = X ^ 4 := by
    simpa [aT2] using mk_solSet [2] (by simp) 4
  have h3 : mk (fun n => (aT3 n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 9)) = X ^ 9 := by
    simpa [aT3, mul_assoc] using mk_solSet [2, 9] (by simp) 9
  have h4 : mk (fun n => (aT4 n : ℤ)) * ((1 - X ^ 9) * (1 - X ^ 14)) = X ^ 23 := by
    simpa [aT4, mul_assoc] using mk_solSet [9, 14] (by simp) 23
  have h5 : mk (fun n => (aT5 n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9)) = X ^ 8 := by
    simpa [aT5, mul_assoc] using mk_solSet [2, 2, 6, 9] (by simp) 8
  have hsum : mk (fun n => (aTotal n : ℤ)) =
      mk (fun n => (aT0 n : ℤ)) + mk (fun n => (aT1 n : ℤ)) + mk (fun n => (aT2 n : ℤ)) +
      mk (fun n => (aT3 n : ℤ)) + mk (fun n => (aT4 n : ℤ)) + mk (fun n => (aT5 n : ℤ)) := by
    ext n; simp [aTotal]
  have hd1 : D_wu = (1 - X ^ 3) * Q1 := by unfold D_wu Q1; ring
  have hd2 : D_wu = (1 - X ^ 2) * Q2 := by unfold D_wu Q2; ring
  have hd3 : D_wu = ((1 - X ^ 2) * (1 - X ^ 9)) * Q3 := by unfold D_wu Q3; ring
  have hd4 : D_wu = ((1 - X ^ 9) * (1 - X ^ 14)) * Q4 := by unfold D_wu Q4; ring
  have hd5 : D_wu = ((1 - X ^ 2) * (1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9)) * Q5 := by unfold D_wu Q5; ring
  have hN : X * D_wu + X ^ 3 * Q1 + X ^ 4 * Q2 + X ^ 9 * Q3 + X ^ 23 * Q4 + X ^ 8 * Q5 = N_wu := by
    unfold D_wu N_wu Q1 Q2 Q3 Q4 Q5; ring
  rw [hsum]
  calc (mk (fun n => (aT0 n : ℤ)) + mk (fun n => (aT1 n : ℤ)) + mk (fun n => (aT2 n : ℤ)) +
        mk (fun n => (aT3 n : ℤ)) + mk (fun n => (aT4 n : ℤ)) + mk (fun n => (aT5 n : ℤ))) * D_wu
    = mk (fun n => (aT0 n : ℤ)) * D_wu + mk (fun n => (aT1 n : ℤ)) * D_wu +
        mk (fun n => (aT2 n : ℤ)) * D_wu + mk (fun n => (aT3 n : ℤ)) * D_wu +
        mk (fun n => (aT4 n : ℤ)) * D_wu + mk (fun n => (aT5 n : ℤ)) * D_wu := by ring
    _ = X * D_wu + (mk (fun n => (aT1 n : ℤ)) * (1 - X ^ 3)) * Q1 +
        (mk (fun n => (aT2 n : ℤ)) * (1 - X ^ 2)) * Q2 +
        (mk (fun n => (aT3 n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 9))) * Q3 +
        (mk (fun n => (aT4 n : ℤ)) * ((1 - X ^ 9) * (1 - X ^ 14))) * Q4 +
        (mk (fun n => (aT5 n : ℤ)) * ((1 - X ^ 2) * (1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9))) * Q5 := by
        rw [h0]
        nth_rw 2 [hd1]; nth_rw 2 [hd2]; nth_rw 2 [hd3]; nth_rw 2 [hd4]; nth_rw 2 [hd5]
        ring
    _ = X * D_wu + X ^ 3 * Q1 + X ^ 4 * Q2 + X ^ 9 * Q3 + X ^ 23 * Q4 + X ^ 8 * Q5 := by
        rw [h1, h2, h3, h4, h5]
    _ = N_wu := hN

theorem coeff_X_pow_lt (k n : ℕ) (hk : k < n) : coeff n (X ^ k : PowerSeries ℤ) = 0 := by
  rw [coeff_X_pow, if_neg (by omega)]

theorem coeff_C_mul_X_pow_lt (c : ℤ) (k n : ℕ) (hk : k < n) :
    coeff n (C c * X ^ k : PowerSeries ℤ) = 0 := by
  rw [coeff_C_mul, coeff_X_pow_lt k n hk, mul_zero]

theorem recur_of_gf (f : ℕ → ℤ) (hgf : mk f * D_wu = N_wu) :
    ∀ n : ℕ, 33 < n → f n =
      f (n - 2) + f (n - 6) - f (n - 8) + f (n - 9) - f (n - 11) + f (n - 14) - f (n - 15) -
        f (n - 16) + f (n - 17) - f (n - 20) + f (n - 22) - f (n - 23) + f (n - 25) + f (n - 29) -
        f (n - 31) := by
  intro n hn
  have h := congrArg (coeff n) hgf
  have hrhs : coeff n N_wu = 0 := by
    have hexp : N_wu =
        C (-1) * X ^ 33 + C 1 * X ^ 32 + C (-1) * X ^ 30 + C 1 * X ^ 29 +
        C (-1) * X ^ 28 + C 1 * X ^ 27 + C (-1) * X ^ 25 + C 2 * X ^ 24 +
        C (-1) * X ^ 23 + C 1 * X ^ 22 + C 1 * X ^ 21 + C 2 * X ^ 19 +
        C (-1) * X ^ 18 + C 1 * X ^ 17 + C 2 * X ^ 16 + C (-3) * X ^ 15 +
        C 2 * X ^ 14 + C (-1) * X ^ 13 + C 1 * X ^ 12 + C (-1) * X ^ 10 +
        C 2 * X ^ 9 + C (-1) * X ^ 7 + C 1 * X ^ 6 + C (-1) * X ^ 5 +
        C 1 * X ^ 4 + C 1 * X ^ 1 := by
      unfold N_wu
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [hexp]
    simp only [map_add]
    repeat (rw [coeff_C_mul_X_pow_lt _ _ n (by omega)]; try rw [zero_add])
  rw [hrhs] at h
  unfold D_wu at h
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow_eq, coeff_mk] at h
  simp only [show 31 ≤ n by omega, show 29 ≤ n by omega, show 25 ≤ n by omega,
    show 23 ≤ n by omega, show 22 ≤ n by omega, show 20 ≤ n by omega,
    show 17 ≤ n by omega, show 16 ≤ n by omega, show 15 ≤ n by omega,
    show 14 ≤ n by omega, show 11 ≤ n by omega, show 9 ≤ n by omega,
    show 8 ≤ n by omega, show 6 ≤ n by omega, show 2 ≤ n by omega, ↓reduceIte] at h
  linarith

/-! ## Section 2: Digit representation of Kaprekar differences -/

private theorem list_getElem!_append_left {l₁ l₂ : List ℕ} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂)[i]! = l₁[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

private theorem list_getElem!_append_right {l₁ l₂ : List ℕ} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem ofDigits_eq_sum_range (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ i ∈ Finset.range l.length, l[i]! * 10 ^ i := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, List.getElem!_cons_zero, List.getElem!_cons_succ,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']; ring

theorem ofDigits_reverse_eq_sum_range (l : List ℕ) :
    Nat.ofDigits 10 l.reverse =
      ∑ i ∈ Finset.range l.length, l[i]! * 10 ^ (l.length - 1 - i) := by
  rw [ofDigits_eq_sum_range, List.length_reverse]
  rw [← Finset.sum_range_reflect (fun i => l[i]! * 10 ^ (l.length - 1 - i)) l.length]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hrev : l.reverse[i]! = l[l.length - 1 - i]! := by
    have hi_rev : i < l.reverse.length := by simpa using hi'
    have hidx : l.length - 1 - i < l.length := by omega
    rw [getElem!_pos l.reverse i hi_rev, getElem!_pos l (l.length - 1 - i) hidx,
      List.getElem_reverse]
  rw [hrev, show l.length - 1 - (l.length - 1 - i) = i by omega]

theorem ofDigits_reverse_le (l : List ℕ) (hs : List.Pairwise (· ≤ ·) l) :
    Nat.ofDigits (10 : ℕ) l.reverse ≤ Nat.ofDigits (10 : ℕ) l := by
  have hle : ∀ i < l.length / 2, l[i]! ≤ l[l.length - 1 - i]! := by
    intro i hi
    have h1 : i < l.length := by omega
    have h2 : l.length - 1 - i < l.length := by omega
    have hij : i ≤ l.length - 1 - i := by omega
    rw [getElem!_pos l i h1, getElem!_pos l (l.length - 1 - i) h2]
    rcases eq_or_lt_of_le hij with heq | hlt
    · exact le_of_eq (by congr 1)
    · exact hs.rel_get_of_lt (by simpa using hlt)
  suffices h : (0 : ℤ) ≤ ((Nat.ofDigits (10 : ℕ) l : ℕ) : ℤ) - ((Nat.ofDigits (10 : ℕ) l.reverse : ℕ) : ℤ) by omega
  rw [ofDigits_eq_sum_range l, ofDigits_reverse_eq_sum_range l]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hlhs : ∑ i ∈ Finset.range l.length, ((l[i]! : ℤ) * 10 ^ i - (l[i]! : ℤ) * 10 ^ (l.length - 1 - i)) =
      ∑ i ∈ Finset.range l.length, ((l[i]! : ℤ) - (l[l.length - 1 - i]! : ℤ)) * 10 ^ i := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_range_reflect (fun i => (l[i]! : ℤ) * 10 ^ (l.length - 1 - i)) l.length]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show l.length - 1 - (l.length - 1 - i) = i by omega]; ring
  rw [hlhs]
  set n := l.length
  nth_rw 1 [← Nat.div_add_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, add_zero, two_mul, Finset.sum_range_add]
    have h2 : ∑ x ∈ Finset.range (n / 2), ((l[n / 2 + x]! : ℤ) - (l[n - 1 - (n / 2 + x)]! : ℤ)) * 10 ^ (n / 2 + x) =
        ∑ x ∈ Finset.range (n / 2), ((l[n - 1 - x]! : ℤ) - (l[x]! : ℤ)) * 10 ^ (n - 1 - x) := by
      rw [← Finset.sum_range_reflect (fun x => ((l[n - 1 - x]! : ℤ) - (l[x]! : ℤ)) * 10 ^ (n - 1 - x)) (n / 2)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show n - 1 - (n / 2 - 1 - x) = n / 2 + x by omega, show n - 1 - (n / 2 + x) = n / 2 - 1 - x by omega]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have hxle := hle x hx'
    have hpow : (10 : ℤ) ^ x ≤ 10 ^ (n - 1 - x) := pow_le_pow_right₀ (by omega) (by omega)
    nlinarith
  · rw [hm, two_mul, show n / 2 + n / 2 + 1 = (n / 2 + 1) + n / 2 by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
    have hmid0 : ((l[n / 2]! : ℤ) - (l[n - 1 - n / 2]! : ℤ)) * 10 ^ (n / 2) = 0 := by
      rw [show n - 1 - n / 2 = n / 2 by omega]; ring
    have h2 : ∑ x ∈ Finset.range (n / 2), ((l[n / 2 + 1 + x]! : ℤ) - (l[n - 1 - (n / 2 + 1 + x)]! : ℤ)) * 10 ^ (n / 2 + 1 + x) =
        ∑ x ∈ Finset.range (n / 2), ((l[n - 1 - x]! : ℤ) - (l[x]! : ℤ)) * 10 ^ (n - 1 - x) := by
      rw [← Finset.sum_range_reflect (fun x => ((l[n - 1 - x]! : ℤ) - (l[x]! : ℤ)) * 10 ^ (n - 1 - x)) (n / 2)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show n - 1 - (n / 2 - 1 - x) = n / 2 + 1 + x by omega, show n - 1 - (n / 2 + 1 + x) = n / 2 - 1 - x by omega]
    rw [hmid0, add_zero, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have hxle := hle x hx'
    have hpow : (10 : ℤ) ^ x ≤ 10 ^ (n - 1 - x) := pow_le_pow_right₀ (by omega) (by omega)
    nlinarith

theorem ofDigits_sub_reverse_eq_diff_sum (s : List ℕ) (n : ℕ) (hlen : s.length = n) :
    ((Nat.ofDigits (10 : ℕ) s : ℕ) : ℤ) - ((Nat.ofDigits (10 : ℕ) s.reverse : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (n / 2), ((s[n - 1 - i]! : ℤ) - (s[i]! : ℤ)) * (10 ^ (n - 1 - i) - 10 ^ i) := by
  rw [ofDigits_eq_sum_range s, ofDigits_reverse_eq_sum_range s, hlen]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hlhs : ∑ i ∈ Finset.range n, ((s[i]! : ℤ) * 10 ^ i - (s[i]! : ℤ) * 10 ^ (n - 1 - i)) =
      ∑ i ∈ Finset.range n, ((s[i]! : ℤ) - (s[n - 1 - i]! : ℤ)) * 10 ^ i := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_range_reflect (fun i => (s[i]! : ℤ) * 10 ^ (n - 1 - i)) n]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show n - 1 - (n - 1 - i) = i by omega]; ring
  rw [hlhs]
  nth_rw 1 [← Nat.div_add_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, add_zero, two_mul, Finset.sum_range_add]
    have h2 : ∑ x ∈ Finset.range (n / 2), ((s[n / 2 + x]! : ℤ) - (s[n - 1 - (n / 2 + x)]! : ℤ)) * 10 ^ (n / 2 + x) =
        ∑ x ∈ Finset.range (n / 2), ((s[n - 1 - x]! : ℤ) - (s[x]! : ℤ)) * 10 ^ (n - 1 - x) := by
      rw [← Finset.sum_range_reflect (fun x => ((s[n - 1 - x]! : ℤ) - (s[x]! : ℤ)) * 10 ^ (n - 1 - x)) (n / 2)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show n - 1 - (n / 2 - 1 - x) = n / 2 + x by omega, show n - 1 - (n / 2 + x) = n / 2 - 1 - x by omega]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  · rw [hm, two_mul, show n / 2 + n / 2 + 1 = (n / 2 + 1) + n / 2 by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
    have hmid0 : ((s[n / 2]! : ℤ) - (s[n - 1 - n / 2]! : ℤ)) * 10 ^ (n / 2) = 0 := by
      rw [show n - 1 - n / 2 = n / 2 by omega]; ring
    have h2 : ∑ x ∈ Finset.range (n / 2), ((s[n / 2 + 1 + x]! : ℤ) - (s[n - 1 - (n / 2 + 1 + x)]! : ℤ)) * 10 ^ (n / 2 + 1 + x) =
        ∑ x ∈ Finset.range (n / 2), ((s[n - 1 - x]! : ℤ) - (s[x]! : ℤ)) * 10 ^ (n - 1 - x) := by
      rw [← Finset.sum_range_reflect (fun x => ((s[n - 1 - x]! : ℤ) - (s[x]! : ℤ)) * 10 ^ (n - 1 - x)) (n / 2)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [show n - 1 - (n / 2 - 1 - x) = n / 2 + 1 + x by omega, show n - 1 - (n / 2 + 1 + x) = n / 2 - 1 - x by omega]
    rw [hmid0, add_zero, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring

def diffDigits (d : List ℕ) (m9 : ℕ) : List ℕ :=
  match d with
  | [] => []
  | d0 :: rest =>
    (10 - d0) :: (rest.map (9 - ·) ++ List.replicate m9 9 ++
      [(d0 :: rest).getLast (List.cons_ne_nil d0 rest) - 1] ++ (d0 :: rest).reverse.tail)

theorem diffDigits_length (d : List ℕ) (hd : d ≠ []) (m9 : ℕ) :
    (diffDigits d m9).length = 2 * d.length + m9 := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    simp [diffDigits, List.length_tail, List.length_reverse]
    omega

theorem diffDigits_lt_ten (d : List ℕ) (hd : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (m9 : ℕ) :
    ∀ x ∈ diffDigits d m9, x < 10 := by
  cases d with
  | nil => simp [diffDigits]
  | cons d0 rest =>
    intro x hx
    simp only [diffDigits, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hx
    have hd0 := hd d0 (by simp)
    rcases hx with rfl | (((⟨y, hy, rfl⟩ | ⟨_, rfl⟩) | hx_last) | hx_tail)
    · omega
    · have := hd y (by simp [hy]); omega
    · omega
    · simp only [List.not_mem_nil, or_false] at hx_last
      have hmem : (d0 :: rest).getLast (List.cons_ne_nil d0 rest) ∈ d0 :: rest := List.getLast_mem _
      have := hd _ hmem
      omega
    · have hmem : x ∈ (d0 :: rest).reverse := List.mem_of_mem_tail hx_tail
      rw [List.mem_reverse] at hmem
      exact (hd x hmem).2.trans_lt (by omega)

theorem diffDigits_getLast_ne_zero (d : List ℕ) (hd : d ≠ []) (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9)
    (h1 : d.length = 1 → ∀ x ∈ d, 2 ≤ x) (m9 : ℕ) :
    ∀ h : diffDigits d m9 ≠ [], (diffDigits d m9).getLast h ≠ 0 := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    intro h
    rw [List.getLast_eq_getElem]
    have hlen_pos : 0 < (diffDigits (d0 :: rest) m9).length := List.length_pos_iff_ne_nil.mpr h
    rw [← getElem!_pos (diffDigits (d0 :: rest) m9) _ (by omega)]
    cases rest with
    | nil =>
      have h2 := h1 rfl d0 (by simp)
      have hdd : diffDigits [d0] m9 = ((10 - d0) :: List.replicate m9 9) ++ [d0 - 1] := by
        simp [diffDigits]
      rw [hdd]
      have hlen' : (((10 - d0) :: List.replicate m9 9) ++ [d0 - 1]).length - 1 =
          ((10 - d0) :: List.replicate m9 9).length := by simp
      rw [hlen', list_getElem!_append_right le_rfl, Nat.sub_self]
      simp; omega
    | cons d1 rest1 =>
      have hrev_len : 1 ≤ (d0 :: d1 :: rest1).reverse.tail.length := by
        simp [List.length_tail, List.length_reverse]
      have hdd : diffDigits (d0 :: d1 :: rest1) m9 =
          ((10 - d0) :: ((d1 :: rest1).map (9 - ·) ++ List.replicate m9 9 ++
            [(d0 :: d1 :: rest1).getLast (List.cons_ne_nil d0 _) - 1])) ++
            (d0 :: d1 :: rest1).reverse.tail := by
        simp only [diffDigits, List.cons_append, List.append_assoc]
      set pref := (10 - d0) :: ((d1 :: rest1).map (9 - ·) ++ List.replicate m9 9 ++
        [(d0 :: d1 :: rest1).getLast (List.cons_ne_nil d0 _) - 1])
      have hlen : (diffDigits (d0 :: d1 :: rest1) m9).length =
          pref.length + (d0 :: d1 :: rest1).reverse.tail.length := by
        rw [hdd, List.length_append]
      have hge : pref.length ≤ (diffDigits (d0 :: d1 :: rest1) m9).length - 1 := by omega
      have hsub : (diffDigits (d0 :: d1 :: rest1) m9).length - 1 - pref.length =
          (d0 :: d1 :: rest1).reverse.tail.length - 1 := by omega
      rw [hdd] at hge hsub ⊢
      rw [list_getElem!_append_right hge, hsub]
      have htail_last :
          (d0 :: d1 :: rest1).reverse.tail[(d0 :: d1 :: rest1).reverse.tail.length - 1]! = d0 := by
        have hrev : (d0 :: d1 :: rest1).reverse.tail = (d1 :: rest1).reverse.tail ++ [d0] := by
          have hne1 : (d1 :: rest1).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
          conv_lhs => rw [List.reverse_cons]
          exact List.tail_append_of_ne_nil hne1
        rw [hrev]
        have hlen1 : ((d1 :: rest1).reverse.tail ++ [d0]).length - 1 = (d1 :: rest1).reverse.tail.length := by
          simp
        rw [hlen1, list_getElem!_append_right le_rfl, Nat.sub_self]
        simp
      rw [htail_last]
      have hd0 := hb d0 (by simp)
      omega

theorem ofDigits_int_cons (a : ℕ) (xs : List ℕ) :
    Nat.ofDigits (10 : ℤ) (a :: xs) = (a : ℤ) + 10 * Nat.ofDigits (10 : ℤ) xs := by
  simp [Nat.ofDigits_eq_foldr]

theorem ofDigits_int_nil : Nat.ofDigits (10 : ℤ) [] = 0 := by
  simp [Nat.ofDigits_eq_foldr]

theorem ofDigits_map_nine_sub (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 9) :
    (Nat.ofDigits (10 : ℤ) (l.map (9 - ·))) + Nat.ofDigits (10 : ℤ) l = 10 ^ l.length - 1 := by
  induction l with
  | nil => simp [ofDigits_int_nil]
  | cons a xs ih =>
    have ha : a ≤ 9 := hl a (by simp)
    have hxs : ∀ x ∈ xs, x ≤ 9 := fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, ofDigits_int_cons, List.length_cons]
    have := ih hxs
    push_cast [ha]
    rw [pow_succ']
    linarith

theorem ofDigits_replicate_nine (m9 : ℕ) :
    Nat.ofDigits (10 : ℤ) (List.replicate m9 9) = 10 ^ m9 - 1 := by
  induction m9 with
  | zero => simp [ofDigits_int_nil]
  | succ k ih =>
    rw [List.replicate_succ, ofDigits_int_cons]
    simp only [Nat.cast_ofNat]
    rw [pow_succ', ih]
    ring

theorem ofDigits_cast_int (l : List ℕ) :
    ((Nat.ofDigits (10 : ℕ) l : ℕ) : ℤ) = Nat.ofDigits (10 : ℤ) l := by
  induction l with
  | nil => simp [ofDigits_int_nil]
  | cons a xs ih =>
    rw [Nat.ofDigits_cons, ofDigits_int_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]

theorem ofDigits_diffDigits (d : List ℕ) (hd : d ≠ []) (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (m9 : ℕ) :
    ((Nat.ofDigits (10 : ℕ) (diffDigits d m9) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range d.length, (d[i]! : ℤ) * (10 ^ (2 * d.length + m9 - 1 - i) - 10 ^ i) := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    set L := d0 :: rest
    set r := L.length
    have hd0 := hb d0 (by simp [L])
    have hrest : ∀ x ∈ rest, x ≤ 9 := fun x hx => (hb x (by simp [L, hx])).2
    have hlast_mem : L.getLast (List.cons_ne_nil d0 rest) ∈ L := List.getLast_mem _
    have hlast1 : 1 ≤ L.getLast (List.cons_ne_nil d0 rest) := (hb _ hlast_mem).1
    have hrev_ne : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil d0 rest)
    have hrev_cons : L.reverse = L.getLast (List.cons_ne_nil d0 rest) :: L.reverse.tail := by
      have h1 : L.reverse.head hrev_ne = L.getLast (List.cons_ne_nil d0 rest) :=
        List.head_reverse hrev_ne
      rw [← h1]
      exact (List.cons_head_tail hrev_ne).symm
    have hof_rev : Nat.ofDigits (10 : ℤ) ([(L.getLast (List.cons_ne_nil d0 rest) - 1)] ++ L.reverse.tail) =
        Nat.ofDigits (10 : ℤ) L.reverse - 1 := by
      conv_rhs => rw [hrev_cons]
      simp only [List.singleton_append, ofDigits_int_cons]
      push_cast [hlast1]
      ring
    have hof_bot : Nat.ofDigits (10 : ℤ) ((10 - d0) :: rest.map (9 - ·)) =
        10 ^ r - Nat.ofDigits (10 : ℤ) L := by
      simp only [ofDigits_int_cons]
      have h9 := ofDigits_map_nine_sub rest hrest
      have hL_cons : Nat.ofDigits (10 : ℤ) L = (d0 : ℤ) + 10 * Nat.ofDigits (10 : ℤ) rest :=
        ofDigits_int_cons d0 rest
      push_cast [show d0 ≤ 10 by omega]
      have hr : r = rest.length + 1 := rfl
      rw [hr, pow_succ']
      linarith
    have hdd : diffDigits L m9 = ((10 - d0) :: rest.map (9 - ·)) ++
        (List.replicate m9 9 ++ ([L.getLast (List.cons_ne_nil d0 rest) - 1] ++ L.reverse.tail)) := by
      simp only [diffDigits, L, List.cons_append, List.append_assoc]
    rw [hdd, Nat.ofDigits_append, Nat.ofDigits_append]
    have hlen1 : ((10 - d0) :: rest.map (9 - ·)).length = r := by simp [r, L]
    have hlen2 : (List.replicate m9 9).length = m9 := List.length_replicate
    rw [hlen1, hlen2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ofDigits_cast_int]
    rw [hof_bot, ofDigits_replicate_nine, hof_rev]
    have hexp : (10 : ℤ) ^ r - Nat.ofDigits (10 : ℤ) L +
        (10 : ℤ) ^ r * ((10 ^ m9 - 1) + 10 ^ m9 * (Nat.ofDigits (10 : ℤ) L.reverse - 1)) =
        (10 : ℤ) ^ (r + m9) * Nat.ofDigits (10 : ℤ) L.reverse - Nat.ofDigits (10 : ℤ) L := by
      rw [pow_add]; ring
    rw [hexp, ← ofDigits_cast_int L, ← ofDigits_cast_int L.reverse,
      ofDigits_eq_sum_range L, ofDigits_reverse_eq_sum_range L]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hpow : (10 : ℤ) ^ (r + m9) * 10 ^ (r - 1 - i) = 10 ^ (2 * r + m9 - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    calc (10 : ℤ) ^ (r + m9) * (L[i]! * 10 ^ (r - 1 - i)) - L[i]! * 10 ^ i
      = L[i]! * (10 ^ (r + m9) * 10 ^ (r - 1 - i) - 10 ^ i) := by ring
      _ = L[i]! * (10 ^ (2 * r + m9 - 1 - i) - 10 ^ i) := by rw [hpow]

/-! ## Section 3: DiffCount, digit multiplicities, and quantile helpers -/

structure DiffCount where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  m9 : ℕ
  deriving DecidableEq

namespace DiffCount

def r (p : DiffCount) : ℕ := p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1

def len (p : DiffCount) : ℕ := 2 * p.r + p.m9

def cAt (p : DiffCount) (v : ℕ) : ℕ :=
  match v with
  | 1 => p.c1
  | 2 => p.c2
  | 3 => p.c3
  | 4 => p.c4
  | 5 => p.c5
  | 6 => p.c6
  | 7 => p.c7
  | 8 => p.c8
  | 9 => p.c9
  | _ => 0

theorem cAt_eq_zero_of_gt_nine (p : DiffCount) {v : ℕ} (hv : 9 < v) : p.cAt v = 0 := by
  match v, hv with
  | _ + 10, _ => rfl

def C (p : DiffCount) (v : ℕ) : ℕ :=
  match v with
  | 1 => p.r
  | 2 => p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2
  | 3 => p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3
  | 4 => p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4
  | 5 => p.c9 + p.c8 + p.c7 + p.c6 + p.c5
  | 6 => p.c9 + p.c8 + p.c7 + p.c6
  | 7 => p.c9 + p.c8 + p.c7
  | 8 => p.c9 + p.c8
  | 9 => p.c9
  | _ => 0

def posDiffs (p : DiffCount) : List ℕ :=
  List.replicate p.c9 9 ++ List.replicate p.c8 8 ++ List.replicate p.c7 7 ++
  List.replicate p.c6 6 ++ List.replicate p.c5 5 ++ List.replicate p.c4 4 ++
  List.replicate p.c3 3 ++ List.replicate p.c2 2 ++ List.replicate p.c1 1

theorem posDiffs_length (p : DiffCount) : p.posDiffs.length = p.r := by
  simp [posDiffs, r, List.length_append, List.length_replicate]; omega

theorem posDiffs_bounds (p : DiffCount) : ∀ x ∈ p.posDiffs, 1 ≤ x ∧ x ≤ 9 := by
  intro x hx
  simp only [posDiffs, List.mem_append, List.mem_replicate] at hx
  rcases hx with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

private theorem pairwise_ge_append {a b : List ℕ} (ha : List.Pairwise (· ≥ ·) a)
    (hb : List.Pairwise (· ≥ ·) b) (hab : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) :
    List.Pairwise (· ≥ ·) (a ++ b) :=
  List.pairwise_append.mpr ⟨ha, hb, fun x hx y hy => hab x hx y hy⟩

theorem posDiffs_pairwise_ge (p : DiffCount) : List.Pairwise (· ≥ ·) p.posDiffs := by
  have hrep : ∀ (k a : ℕ), List.Pairwise (· ≥ ·) (List.replicate k a) := fun k a =>
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  unfold posDiffs
  apply pairwise_ge_append
  · apply pairwise_ge_append
    · apply pairwise_ge_append
      · apply pairwise_ge_append
        · apply pairwise_ge_append
          · apply pairwise_ge_append
            · apply pairwise_ge_append
              · exact pairwise_ge_append (hrep _ _) (hrep _ _) (by intro x hx y hy; rw [List.mem_replicate] at hx hy; omega)
              · exact hrep _ _
              · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
            · exact hrep _ _
            · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
          · exact hrep _ _
          · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
        · exact hrep _ _
        · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
      · exact hrep _ _
      · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
    · exact hrep _ _
    · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega
  · exact hrep _ _
  · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega

theorem posDiffs_count (p : DiffCount) (v : ℕ) : p.posDiffs.count v = p.cAt v := by
  simp only [posDiffs, List.count_append, List.count_replicate]
  rcases Nat.lt_trichotomy v 9 with hv9 | rfl | hv9
  · interval_cases v <;> simp [cAt]
  · simp [cAt]
  · have hne : 9 ≠ v ∧ 8 ≠ v ∧ 7 ≠ v ∧ 6 ≠ v ∧ 5 ≠ v ∧ 4 ≠ v ∧ 3 ≠ v ∧ 2 ≠ v ∧ 1 ≠ v := by omega
    simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2, p.cAt_eq_zero_of_gt_nine hv9]

theorem countP_le_eq_sum (s : List ℕ) (a : ℕ) :
    s.countP (fun x => decide (x ≤ a)) = ∑ u ∈ Finset.range (a + 1), s.count u := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.count_cons, decide_eq_true_eq]
    rw [Finset.sum_add_distrib, ← ih]
    have hx : (if x ≤ a then 1 else 0) =
        ∑ u ∈ Finset.range (a + 1), if (x == u) = true then 1 else 0 := by
      simp only [beq_iff_eq]
      by_cases hxa : x ≤ a
      · rw [if_pos hxa, Finset.sum_eq_single x]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro hx'; exact absurd (Finset.mem_range.mpr (by omega)) hx'
      · rw [if_neg hxa]; symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have := Finset.mem_range.mp hu; simp [show x ≠ u by omega]
    omega

theorem countP_ge_eq_sum (s : List ℕ) (hs : ∀ x ∈ s, x < 10) (b : ℕ) :
    s.countP (fun x => decide (b ≤ x)) = ∑ u ∈ Finset.Icc b 9, s.count u := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx10 : x < 10 := hs x (by simp)
    have hxs : ∀ y ∈ xs, y < 10 := fun y hy => hs y (List.mem_cons_of_mem x hy)
    simp only [List.countP_cons, List.count_cons, decide_eq_true_eq]
    rw [Finset.sum_add_distrib, ← ih hxs]
    have hx : (if b ≤ x then 1 else 0) =
        ∑ u ∈ Finset.Icc b 9, if (x == u) = true then 1 else 0 := by
      simp only [beq_iff_eq]
      by_cases hbx : b ≤ x
      · rw [if_pos hbx, Finset.sum_eq_single x]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro hx'; exact absurd (Finset.mem_Icc.mpr ⟨hbx, by omega⟩) hx'
      · rw [if_neg hbx]; symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have := Finset.mem_Icc.mp hu; simp [show x ≠ u by omega]
    omega

theorem pairwise_le_getElem_le_iff (s : List ℕ) (hs : List.Pairwise (· ≤ ·) s) (a i : ℕ)
    (hi : i < s.length) :
    s[i]! ≤ a ↔ i < s.countP (fun x => decide (x ≤ a)) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases hs with
    | cons hrel hxs =>
      rw [List.countP_cons]
      by_cases hx : x ≤ a
      · simp only [decide_eq_true hx, ↓reduceIte]
        cases i with
        | zero => simp [hx]
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simp only [List.getElem!_cons_succ, Nat.add_lt_add_iff_right]
          exact ih hxs j hi
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hcount0 : xs.countP (fun y => decide (y ≤ a)) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [decide_eq_true_eq]
          have := hrel y hy
          omega
        rw [hcount0]
        simp only [Nat.not_lt_zero, iff_false]
        cases i with
        | zero => simpa using hx
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          rw [getElem!_pos (x :: xs) (j + 1) (by simp; omega)]
          have hy : xs[j] ∈ xs := List.getElem_mem _
          have := hrel xs[j] hy
          simp only [List.getElem_cons_succ]
          omega

theorem pairwise_ge_getElem_ge_iff (l : List ℕ) (hl : List.Pairwise (· ≥ ·) l) (v i : ℕ)
    (hi : i < l.length) :
    v ≤ l[i]! ↔ i < l.countP (fun x => decide (v ≤ x)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases hl with
    | cons hrel hxs =>
      rw [List.countP_cons]
      by_cases hx : v ≤ x
      · simp only [decide_eq_true hx, ↓reduceIte]
        cases i with
        | zero => simp [hx]
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simp only [List.getElem!_cons_succ, Nat.add_lt_add_iff_right]
          exact ih hxs j hi
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hcount0 : xs.countP (fun y => decide (v ≤ y)) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [decide_eq_true_eq]
          have := hrel y hy
          omega
        rw [hcount0]
        simp only [Nat.not_lt_zero, iff_false]
        cases i with
        | zero => simpa using hx
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          rw [getElem!_pos (x :: xs) (j + 1) (by simp; omega)]
          have hy : xs[j] ∈ xs := List.getElem_mem _
          have := hrel xs[j] hy
          simp only [List.getElem_cons_succ]
          omega

theorem countP_ge_add_countP_le (s : List ℕ) (b : ℕ) (hb : 1 ≤ b) :
    s.countP (fun x => decide (b ≤ x)) + s.countP (fun x => decide (x ≤ b - 1)) = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    by_cases hbx : b ≤ x
    · have : ¬(x ≤ b - 1) := by omega
      simp [hbx, this]; omega
    · have : x ≤ b - 1 := by omega
      simp [hbx, this]; omega

theorem pairwise_le_rev_ge_iff (s : List ℕ) (hs : List.Pairwise (· ≤ ·) s) (b i : ℕ)
    (hi : i < s.length) :
    b ≤ s[s.length - 1 - i]! ↔ i < s.countP (fun x => decide (b ≤ x)) := by
  by_cases hb : 1 ≤ b
  · have hidx : s.length - 1 - i < s.length := by omega
    have hsum := countP_ge_add_countP_le s b hb
    have hiff := pairwise_le_getElem_le_iff s hs (b - 1) (s.length - 1 - i) hidx
    omega
  · have hb0 : b = 0 := by omega
    subst hb0
    have hall : s.countP (fun x => decide (0 ≤ x)) = s.length := by
      rw [List.countP_eq_length]; intro x _; simp
    rw [hall]
    simp [hi]

theorem posDiffs_countP_ge (p : DiffCount) (v : ℕ) (hv1 : 1 ≤ v) (hv9 : v ≤ 9) :
    p.posDiffs.countP (fun x => decide (v ≤ x)) = p.C v := by
  simp only [posDiffs, List.countP_append, List.countP_replicate]
  interval_cases v <;> (simp [C, r]; try omega)

theorem posDiffs_getElem_ge_iff (p : DiffCount) (v : ℕ) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (i : ℕ) (hi : i < p.r) :
    v ≤ p.posDiffs[i]! ↔ i < p.C v := by
  have hlt : i < p.posDiffs.length := by rw [p.posDiffs_length]; exact hi
  rw [pairwise_ge_getElem_ge_iff p.posDiffs p.posDiffs_pairwise_ge v i hlt]
  rw [p.posDiffs_countP_ge v hv1 hv9]

theorem C_mono (p : DiffCount) {u v : ℕ} (hu1 : 1 ≤ u) (huv : u ≤ v) (hv9 : v ≤ 9) :
    p.C v ≤ p.C u := by
  have hu9 : u ≤ 9 := by omega
  interval_cases u <;> interval_cases v <;> (simp [C, r]; try omega)

theorem d0_eq_dmax (p : DiffCount) (dmax : ℕ) (hmax1 : 1 ≤ dmax) (hmax9 : dmax ≤ 9)
    (hc : 1 ≤ p.cAt dmax) (habove : ∀ v, dmax < v → p.cAt v = 0) :
    p.posDiffs[0]! = dmax := by
  have hr : 1 ≤ p.r := by interval_cases dmax <;> simp [cAt] at hc <;> simp [r] <;> omega
  have hc_dmax : 1 ≤ p.C dmax := by
    interval_cases dmax <;> simp [cAt] at hc <;> simp [C, r] <;> omega
  have hge : dmax ≤ p.posDiffs[0]! :=
    (p.posDiffs_getElem_ge_iff dmax hmax1 hmax9 0 hr).mpr hc_dmax
  by_cases h9 : dmax = 9
  · subst h9
    have hlt : 0 < p.posDiffs.length := by rw [p.posDiffs_length]; exact hr
    have hmem : p.posDiffs[0]! ∈ p.posDiffs := by rw [getElem!_pos p.posDiffs 0 hlt]; exact List.getElem_mem _
    have := p.posDiffs_bounds _ hmem
    omega
  · have hC0 : p.C (dmax + 1) = 0 := by
      have h1 := habove 9; have h2 := habove 8; have h3 := habove 7; have h4 := habove 6
      have h5 := habove 5; have h6 := habove 4; have h7 := habove 3; have h8 := habove 2
      interval_cases dmax <;> simp_all [cAt, C]
    have hnot : ¬(dmax + 1 ≤ p.posDiffs[0]!) := by
      rw [p.posDiffs_getElem_ge_iff (dmax + 1) (by omega) (by omega) 0 hr, hC0]
      simp
    omega

theorem dlast_eq_dmin (p : DiffCount) (dmin : ℕ) (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9)
    (hc : 1 ≤ p.cAt dmin) (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) :
    p.posDiffs[p.r - 1]! = dmin := by
  have hr : 1 ≤ p.r := by interval_cases dmin <;> simp [cAt] at hc <;> simp [r] <;> omega
  have hC_dmin : p.C dmin = p.r := by
    have h1 := hbelow 1; have h2 := hbelow 2; have h3 := hbelow 3; have h4 := hbelow 4
    have h5 := hbelow 5; have h6 := hbelow 6; have h7 := hbelow 7; have h8 := hbelow 8
    interval_cases dmin <;> simp_all [cAt, C, r] <;> omega
  have hge : dmin ≤ p.posDiffs[p.r - 1]! := by
    rw [p.posDiffs_getElem_ge_iff dmin hmin1 hmin9 (p.r - 1) (by omega), hC_dmin]
    omega
  by_cases h9 : dmin = 9
  · subst h9
    have hlt : p.r - 1 < p.posDiffs.length := by rw [p.posDiffs_length]; omega
    have hmem : p.posDiffs[p.r - 1]! ∈ p.posDiffs := by
      rw [getElem!_pos p.posDiffs (p.r - 1) hlt]; exact List.getElem_mem _
    have := p.posDiffs_bounds _ hmem
    omega
  · have hC_succ : p.C (dmin + 1) + p.cAt dmin = p.C dmin := by
      interval_cases dmin <;> simp [cAt, C, r] <;> omega
    have hnot : ¬(dmin + 1 ≤ p.posDiffs[p.r - 1]!) := by
      rw [p.posDiffs_getElem_ge_iff (dmin + 1) (by omega) (by omega) (p.r - 1) (by omega)]
      omega
    omega

theorem map_nine_sub_count (d : List ℕ) (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (v : ℕ) :
    (d.map (9 - ·)).count v = if v ≤ 8 then d.count (9 - v) else 0 := by
  induction d with
  | nil => simp
  | cons a xs ih =>
    have ha := hb a (by simp)
    have hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 9 := fun x hx => hb x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.count_cons, ih hxs, beq_iff_eq]
    split_ifs with hv8 <;> omega

theorem diffDigits_count (p : DiffCount) (dmax dmin : ℕ)
    (hmax1 : 1 ≤ dmax) (hmax9 : dmax ≤ 9) (hcmax : 1 ≤ p.cAt dmax) (habove : ∀ v, dmax < v → p.cAt v = 0)
    (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hcmin : 1 ≤ p.cAt dmin) (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0)
    (v : ℕ) (hv : v < 10) :
    (diffDigits p.posDiffs p.m9).count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0) := by
  have hr : 1 ≤ p.r := by interval_cases dmax <;> simp [cAt] at hcmax <;> simp [r] <;> omega
  have hne : p.posDiffs ≠ [] := by rw [← List.length_pos_iff_ne_nil, p.posDiffs_length]; omega
  obtain ⟨d0, rest, hd_eq⟩ := List.exists_cons_of_ne_nil hne
  have hd0 : d0 = dmax := by
    have := p.d0_eq_dmax dmax hmax1 hmax9 hcmax habove
    simpa [hd_eq] using this
  have hlast_eq : (d0 :: rest).getLast (List.cons_ne_nil d0 rest) = dmin := by
    have hlen : (d0 :: rest).length = p.r := by rw [← hd_eq, p.posDiffs_length]
    have hget : (d0 :: rest).getLast (List.cons_ne_nil d0 rest) = (d0 :: rest)[(d0 :: rest).length - 1] :=
      List.getLast_eq_getElem _
    rw [hget, ← getElem!_pos (d0 :: rest) _ (by omega), hlen, ← hd_eq]
    exact p.dlast_eq_dmin dmin hmin1 hmin9 hcmin hbelow
  have hdd : diffDigits p.posDiffs p.m9 =
      ((10 - d0) :: rest.map (9 - ·)) ++ List.replicate p.m9 9 ++
        [dmin - 1] ++ (d0 :: rest).reverse.tail := by
    rw [hd_eq, diffDigits, hlast_eq]
    simp only [List.cons_append, List.append_assoc]
  have hrev_ne : (d0 :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
  have hrev_cons : (d0 :: rest).reverse = dmin :: (d0 :: rest).reverse.tail := by
    have h1 : (d0 :: rest).reverse.head hrev_ne = (d0 :: rest).getLast (List.cons_ne_nil d0 rest) :=
      List.head_reverse hrev_ne
    rw [← hlast_eq, ← h1]
    exact (List.cons_head_tail hrev_ne).symm
  have htail_count : (d0 :: rest).reverse.tail.count v + (if v = dmin then 1 else 0) = p.cAt v := by
    have hperm : (d0 :: rest).reverse.Perm p.posDiffs := by rw [← hd_eq]; exact List.reverse_perm _
    have hcnt := hperm.count_eq v
    rw [hrev_cons, List.count_cons, p.posDiffs_count] at hcnt
    simp only [beq_iff_eq] at hcnt
    by_cases hdv : v = dmin
    · subst hdv; simp at hcnt ⊢; omega
    · simp [hdv, show dmin ≠ v by omega] at hcnt ⊢; exact hcnt
  have hmap_count : (rest.map (9 - ·)).count v + (if v + dmax = 9 then 1 else 0) =
      if v ≤ 8 then p.cAt (9 - v) else 0 := by
    have hbot : (p.posDiffs.map (9 - ·)).count v = ((d0 :: rest).map (9 - ·)).count v := by rw [hd_eq]
    rw [map_nine_sub_count p.posDiffs p.posDiffs_bounds v, p.posDiffs_count] at hbot
    rw [List.map_cons, List.count_cons, hd0] at hbot
    simp only [beq_iff_eq] at hbot
    by_cases hv8 : v ≤ 8 <;> by_cases hv9 : v + dmax = 9 <;>
      simp [hv8, hv9, show 9 - dmax = v ↔ v + dmax = 9 by omega] at hbot ⊢ <;> omega
  rw [hdd]
  simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate, beq_iff_eq]
  have hlast_cnt : (if dmin - 1 = v then 1 else 0) = if v + 1 = dmin then 1 else 0 := by
    split_ifs <;> omega
  have hhead_cnt : (if 10 - d0 = v then 1 else 0) = if v + dmax = 10 then 1 else 0 := by
    rw [hd0]; split_ifs <;> omega
  have h9_zero : p.cAt 0 = 0 := rfl
  rw [hlast_cnt, hhead_cnt]
  by_cases hv9eq : v = 9
  · subst hv9eq
    have hd9 : ¬((9 : ℕ) + dmax = 9) := by omega
    have hm0 : (rest.map (9 - ·)).count 9 = 0 := by
      have h1 : ¬((9 : ℕ) ≤ 8) := by omega
      simp only [h1, hd9, ↓reduceIte, add_zero] at hmap_count
      exact hmap_count
    have hd9a : ¬((9 : ℕ) + 1 = dmin) := by omega
    simp only [hm0, hd9, hd9a, Nat.sub_self, h9_zero, show (9 : ℕ) ≤ 9 by omega,
      ↓reduceIte, add_zero, zero_add] at htail_count ⊢
    omega
  · have hv8 : v ≤ 8 := by omega
    have hv9le : v ≤ 9 := by omega
    have h9ne : 9 ≠ v := fun h => hv9eq h.symm
    simp only [hv8, hv9le, ↓reduceIte] at hmap_count ⊢
    simp only [h9ne, hv9eq, ↓reduceIte, add_zero]
    omega

end DiffCount

/-! ## Section 4: Quantile completeness proof (Fixed n -> T1..T5) -/

def NonIncList (l : List ℕ) : Prop :=
  List.Pairwise (· ≥ ·) l ∧ ∀ x ∈ l, x ≤ 9

theorem noninc_eq_posDiffs_append (l : List ℕ) (hl : NonIncList l) :
    let p : DiffCount := ⟨l.count 1, l.count 2, l.count 3, l.count 4, l.count 5,
      l.count 6, l.count 7, l.count 8, l.count 9, 0⟩
    l = p.posDiffs ++ List.replicate (l.count 0) 0 := by
  intro p
  have hr : List.Pairwise (· ≥ ·) (p.posDiffs ++ List.replicate (l.count 0) 0) := by
    refine List.pairwise_append.mpr ⟨p.posDiffs_pairwise_ge,
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a ha b hb
    have ha' := p.posDiffs_bounds a ha
    rw [List.mem_replicate] at hb
    omega
  have hperm : l.Perm (p.posDiffs ++ List.replicate (l.count 0) 0) := by
    rw [List.perm_iff_count]
    intro v
    rw [List.count_append, p.posDiffs_count, List.count_replicate]
    by_cases hv : v ≤ 9
    · interval_cases v <;> simp [DiffCount.cAt, p, eq_comm]
    · have hv0 : l.count v = 0 := List.count_eq_zero.mpr fun hmem => by have := hl.2 v hmem; omega
      have hc0 : p.cAt v = 0 := p.cAt_eq_zero_of_gt_nine (by omega)
      rw [hv0, hc0]
      simp [show (0 : ℕ) ≠ v by omega]
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hl.1 hr

def L (s : List ℕ) (a : ℕ) : ℕ := ∑ u ∈ Finset.range (a + 1), s.count u
def R (s : List ℕ) (b : ℕ) : ℕ := ∑ u ∈ Finset.Icc b 9, s.count u

theorem L_zero (s : List ℕ) : L s 0 = s.count 0 := by simp [L]
theorem L_one (s : List ℕ) : L s 1 = s.count 0 + s.count 1 := by simp [L, Finset.sum_range_succ]
theorem L_two (s : List ℕ) : L s 2 = s.count 0 + s.count 1 + s.count 2 := by
  simp [L, Finset.sum_range_succ]
theorem L_three (s : List ℕ) : L s 3 = s.count 0 + s.count 1 + s.count 2 + s.count 3 := by
  simp [L, Finset.sum_range_succ]
theorem L_four (s : List ℕ) :
    L s 4 = s.count 0 + s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  simp [L, Finset.sum_range_succ]
theorem L_five (s : List ℕ) :
    L s 5 = L s 4 + s.count 5 := by simp [L, Finset.sum_range_succ]
theorem L_six (s : List ℕ) :
    L s 6 = L s 4 + s.count 5 + s.count 6 := by simp [L, Finset.sum_range_succ]
theorem L_seven (s : List ℕ) :
    L s 7 = L s 4 + s.count 5 + s.count 6 + s.count 7 := by simp [L, Finset.sum_range_succ]
theorem L_eight (s : List ℕ) :
    L s 8 = L s 4 + s.count 5 + s.count 6 + s.count 7 + s.count 8 := by
  simp [L, Finset.sum_range_succ]

theorem R_ten (s : List ℕ) : R s 10 = 0 := by simp [R]
theorem R_nine (s : List ℕ) : R s 9 = s.count 9 := by simp [R]
theorem R_eight (s : List ℕ) : R s 8 = s.count 8 + s.count 9 := by
  simp [R, show Finset.Icc 8 9 = {8, 9} by decide]
theorem R_seven (s : List ℕ) : R s 7 = s.count 7 + s.count 8 + s.count 9 := by
  simp [R, show Finset.Icc 7 9 = {7, 8, 9} by decide]; ring
theorem R_six (s : List ℕ) : R s 6 = s.count 6 + s.count 7 + s.count 8 + s.count 9 := by
  simp [R, show Finset.Icc 6 9 = {6, 7, 8, 9} by decide]; ring
theorem R_five (s : List ℕ) :
    R s 5 = s.count 5 + s.count 6 + s.count 7 + s.count 8 + s.count 9 := by
  simp [R, show Finset.Icc 5 9 = {5, 6, 7, 8, 9} by decide]; ring

theorem L_eq_countP (s : List ℕ) (a : ℕ) :
    L s a = s.countP (fun x => decide (x ≤ a)) :=
  (DiffCount.countP_le_eq_sum s a).symm

theorem R_eq_countP (s : List ℕ) (hs : ∀ x ∈ s, x < 10) (b : ℕ) :
    R s b = s.countP (fun x => decide (b ≤ x)) :=
  (DiffCount.countP_ge_eq_sum s hs b).symm

theorem quantile_upper_C (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    {v a b i : ℕ} (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hi : i < p.r)
    (ha : a = 0 ∨ L s (a - 1) ≤ i) (hb : b = 9 ∨ R s (b + 1) ≤ i) (hba : b - a < v) :
    p.C v ≤ i := by
  have hir : i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
  have hnr : n - 1 - i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
  have hsa : a ≤ s[i]! := by
    rcases ha with rfl | hL
    · omega
    · by_contra hlt
      have hsle : s[i]! ≤ a - 1 := by omega
      rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort (a - 1) i hir, ← L_eq_countP] at hsle
      omega
  have hsb : s[n - 1 - i]! ≤ b := by
    rcases hb with rfl | hR
    · have : s[n - 1 - i]! ∈ s := by rw [getElem!_pos s _ hnr]; exact List.getElem_mem _
      have := hs_lt _ this; omega
    · by_contra hlt
      have hsge : b + 1 ≤ s[n - 1 - i]! := by omega
      rw [← hs_len] at hsge
      have := (DiffCount.pairwise_le_rev_ge_iff s hs_sort (b + 1) i hir).mp hsge
      rw [← R_eq_countP s hs_lt] at this
      omega
  have hd : p.posDiffs[i]! < v := by
    rw [← hdiff i hi]; omega
  by_contra hlt
  have hC := (p.posDiffs_getElem_ge_iff v hv1 hv9 i hi).mpr (by omega)
  omega

theorem quantile_lower_C (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    {v a b i : ℕ} (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hi : i < p.r)
    (ha : i < L s a) (hb : i < R s b) (hba : v ≤ b - a) :
    i + 1 ≤ p.C v := by
  have hir : i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
  have hsa : s[i]! ≤ a := by
    rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort a i hir, ← L_eq_countP]; exact ha
  have hsb : b ≤ s[n - 1 - i]! := by
    rw [← hs_len]
    rw [DiffCount.pairwise_le_rev_ge_iff s hs_sort b i hir, ← R_eq_countP s hs_lt]; exact hb
  have hd : v ≤ p.posDiffs[i]! := by rw [← hdiff i hi]; omega
  exact (p.posDiffs_getElem_ge_iff v hv1 hv9 i hi).mp hd

theorem quantile_at_diff (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    {v a i : ℕ} (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hi_lt : i < p.C v) (hi_ge : p.C (v + 1) ≤ i)
    (ha : i < L s a) :
    R s (a + v + 1) ≤ i := by
  have hir : i < p.r := lt_of_lt_of_le hi_lt (p.C_mono (by omega) hv1 hv9)
  have hlen_i : i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
  have hsa : s[i]! ≤ a := by
    rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort a i hlen_i, ← L_eq_countP]; exact ha
  have hd_ge : v ≤ p.posDiffs[i]! := (p.posDiffs_getElem_ge_iff v hv1 hv9 i hir).mpr hi_lt
  have hd_le : p.posDiffs[i]! ≤ v := by
    by_cases h9 : v = 9
    · subst h9; have hi_d : i < p.posDiffs.length := by rw [p.posDiffs_length]; exact hir
      have := p.posDiffs_bounds p.posDiffs[i]! (by rw [getElem!_pos p.posDiffs i hi_d]; exact List.getElem_mem _)
      omega
    · have hnot : ¬(v + 1 ≤ p.posDiffs[i]!) := by
        rw [p.posDiffs_getElem_ge_iff (v + 1) (by omega) (by omega) i hir]; omega
      omega
  have hd_eq : s[n - 1 - i]! - s[i]! = v := by rw [hdiff i hir]; omega
  have hsb : ¬(a + v + 1 ≤ s[n - 1 - i]!) := by omega
  by_contra hR
  have hR' : i < R s (a + v + 1) := by omega
  rw [R_eq_countP s hs_lt, ← DiffCount.pairwise_le_rev_ge_iff s hs_sort (a + v + 1) i hlen_i, hs_len] at hR'
  exact hsb hR'

theorem list_sum_eq_sum_count (s : List ℕ) (hs : ∀ x ∈ s, x < 10) :
    (s.sum : ℤ) = ∑ u ∈ Finset.range 10, (u : ℤ) * s.count u := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ y ∈ xs, y < 10 := fun y hy => hs y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    rw [ih hxs]
    have hadd : ∑ u ∈ Finset.range 10, (u : ℤ) * ((xs.count u : ℤ) + if x = u then 1 else 0) =
        (∑ u ∈ Finset.range 10, (u : ℤ) * xs.count u) + (x : ℤ) := by
      have hx_sum : ∑ u ∈ Finset.range 10, (u : ℤ) * (if x = u then 1 else 0) = (x : ℤ) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro hx'; exact absurd (Finset.mem_range.mpr hx) hx'
      rw [← hx_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    linarith

theorem pairwise_take_le (s : List ℕ) (hs : List.Pairwise (· ≤ ·) s) (a : ℕ) :
    s.take (L s a) = s.filter (fun x => decide (x ≤ a)) := by
  rw [L_eq_countP]
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases hs with
    | cons hrel hxs =>
      simp only [List.countP_cons, List.filter_cons, decide_eq_true_eq]
      by_cases hx : x ≤ a
      · simp [hx, ih hxs]
      · have h0 : xs.countP (fun y => decide (y ≤ a)) = 0 := by
          rw [List.countP_eq_zero]; intro y hy; simp only [decide_eq_true_eq]
          have := hrel y hy; omega
        have hf0 : xs.filter (fun y => decide (y ≤ a)) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy; simp only [decide_eq_true_eq]
          have := hrel y hy; omega
        simp [hx, h0, hf0]

private theorem sum_take_eq_sum_range (s : List ℕ) (k : ℕ) (hk : k ≤ s.length) :
    (s.take k).sum = ∑ i ∈ Finset.range k, s[i]! := by
  induction k generalizing s with
  | zero => simp
  | succ m ih =>
    cases s with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ',
        List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [ih xs (by simp at hk; omega)]
      ring

private theorem count_filter_le (s : List ℕ) (a u : ℕ) :
    (s.filter (fun x => decide (x ≤ a))).count u = if u ≤ a then s.count u else 0 := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq]
    by_cases hxu : u = x
    · subst hxu
      by_cases hx : u ≤ a <;> simp [hx, ih]
    · by_cases hx : x ≤ a <;> simp [hx, ih, show x ≠ u from fun h => hxu h.symm]

theorem pairwise_take_drop_sum_val (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s)
    (hs_lt : ∀ x ∈ s, x < 10) (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hL4 : L s 4 = p.r) (midVal : ℕ) (hmid : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = midVal) :
    (p.m9 * midVal : ℤ) + 2 * (∑ u ∈ Finset.range 5, (u : ℤ) * s.count u) +
      (9 * p.c9 + 8 * p.c8 + 7 * p.c7 + 6 * p.c6 + 5 * p.c5 + 4 * p.c4 + 3 * p.c3 + 2 * p.c2 + p.c1 : ℤ) =
      ∑ u ∈ Finset.range 10, (u : ℤ) * s.count u := by
  have hn_eq : n = p.r + p.m9 + p.r := by unfold DiffCount.len at hp_len; omega
  have hsum_s : (s.sum : ℤ) = ∑ i ∈ Finset.range n, (s[i]! : ℤ) := by
    rw [← hs_len]
    clear hs_sort hs_len hp_len hdiff hL4 hmid hn_eq
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
        List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.cast_add]
      rw [ih (fun y hy => hs_lt y (List.mem_cons_of_mem x hy))]
      ring
  have hsplit : (s.sum : ℤ) =
      (∑ i ∈ Finset.range p.r, (s[i]! : ℤ)) +
      (∑ i ∈ Finset.range p.m9, (s[p.r + i]! : ℤ)) +
      (∑ i ∈ Finset.range p.r, (s[n - 1 - i]! : ℤ)) := by
    rw [hsum_s, hn_eq, Finset.sum_range_add, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect (fun i => (s[p.r + p.m9 + p.r - 1 - i]! : ℤ)) p.r]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    congr 2; omega
  have hlo : (∑ i ∈ Finset.range p.r, (s[i]! : ℤ)) = ∑ u ∈ Finset.range 5, (u : ℤ) * s.count u := by
    have htake : (s.take p.r).sum = ∑ i ∈ Finset.range p.r, s[i]! :=
      sum_take_eq_sum_range s p.r (by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega)
    have htake' : ((s.take p.r).sum : ℤ) = ∑ i ∈ Finset.range p.r, (s[i]! : ℤ) := by
      exact_mod_cast htake
    have hf : s.take p.r = s.filter (fun x => decide (x ≤ 4)) := by
      rw [← hL4]; exact pairwise_take_le s hs_sort 4
    have hsum_flt := list_sum_eq_sum_count (s.filter (fun x => decide (x ≤ 4)))
      (fun x hx => hs_lt x (List.mem_of_mem_filter hx))
    have hcnt_flt : ∀ u, (s.filter (fun x => decide (x ≤ 4))).count u =
        if u ≤ 4 then s.count u else 0 := fun u => count_filter_le s 4 u
    rw [← htake', hf, hsum_flt]
    simp_rw [hcnt_flt]
    rw [show (10 : ℕ) = 5 + 5 by rfl,
      Finset.sum_range_add (fun u => (u : ℤ) * ↑(if u ≤ 4 then s.count u else 0)) 5 5]
    have h0 : ∑ x ∈ Finset.range 5, ((5 + x : ℕ) : ℤ) * ↑(if 5 + x ≤ 4 then s.count (5 + x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_; simp [show ¬(5 + x ≤ 4) by omega]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    simp [show u ≤ 4 by omega]
  have hmid_sum : (∑ i ∈ Finset.range p.m9, (s[p.r + i]! : ℤ)) = p.m9 * midVal := by
    have : ∀ i ∈ Finset.range p.m9, (s[p.r + i]! : ℤ) = midVal := fun i hi => by
      have := hmid (p.r + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
      exact_mod_cast this
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiffs_sum : (∑ i ∈ Finset.range p.r, ((s[n - 1 - i]! : ℤ) - (s[i]! : ℤ))) =
      9 * p.c9 + 8 * p.c8 + 7 * p.c7 + 6 * p.c6 + 5 * p.c5 + 4 * p.c4 + 3 * p.c3 + 2 * p.c2 + p.c1 := by
    have h1 : ∀ i ∈ Finset.range p.r, ((s[n - 1 - i]! : ℤ) - (s[i]! : ℤ)) = (p.posDiffs[i]! : ℤ) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hle : s[i]! ≤ s[n - 1 - i]! := by
        have hir : i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
        have hnr : n - 1 - i < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
        rw [getElem!_pos s i hir, getElem!_pos s (n - 1 - i) hnr]
        exact hs_sort.rel_get_of_lt (by simpa using (by omega : i < n - 1 - i))
      have := hdiff i hi'
      omega
    rw [Finset.sum_congr rfl h1]
    have hsum_pos : (∑ i ∈ Finset.range p.r, (p.posDiffs[i]! : ℤ)) = (p.posDiffs.sum : ℤ) := by
      rw [← p.posDiffs_length]
      clear hs_len hp_len hdiff hL4 hmid hn_eq hsum_s hsplit hlo hmid_sum h1
      induction p.posDiffs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.length_cons, Finset.sum_range_succ', List.getElem!_cons_zero,
          List.getElem!_cons_succ, List.sum_cons, Nat.cast_add]
        linarith
    rw [hsum_pos, list_sum_eq_sum_count p.posDiffs (fun x hx => by have := p.posDiffs_bounds x hx; omega)]
    simp_rw [p.posDiffs_count]
    norm_num [Finset.sum_range_succ, DiffCount.cAt]
    ring
  have hsub : (∑ i ∈ Finset.range p.r, (s[n - 1 - i]! : ℤ)) =
      (∑ i ∈ Finset.range p.r, (s[i]! : ℤ)) +
        (9 * p.c9 + 8 * p.c8 + 7 * p.c7 + 6 * p.c6 + 5 * p.c5 + 4 * p.c4 + 3 * p.c3 + 2 * p.c2 + p.c1) := by
    rw [← hdiffs_sum, Finset.sum_sub_distrib]; ring
  rw [list_sum_eq_sum_count s hs_lt] at hsplit
  rw [hsplit, hmid_sum, hsub, hlo]
  ring

theorem universal_sum_identity (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hL4 : L s 4 = p.r) (midVal : ℕ) (hmid : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = midVal)
    (dmax dmin : ℕ) (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hmax1 : 1 ≤ dmax) (hmax9 : dmax ≤ 9)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0)) :
    ((9 : ℤ) - midVal) * p.m9 + 6 * p.c1 + 3 * p.c2 - 3 * p.c4 - 4 * p.c5 - 3 * p.c6 -
        2 * p.c7 - p.c8 +
      (if dmin ≤ 4 then (1 : ℤ) else if dmin = 5 then -9 else -1) +
      (if dmax ≤ 4 then (1 : ℤ) else if dmax = 5 then 9 else -1) = 0 := by
  let w : ℕ → ℤ := fun v => if v ≤ 4 then -(v : ℤ) else (v : ℤ)
  have htd := pairwise_take_drop_sum_val s hs_sort hs_lt p n hs_len hp_len hdiff hL4 midVal hmid
  have hsum_w : ∑ v ∈ Finset.range 10, w v * s.count v =
      (∑ u ∈ Finset.range 10, (u : ℤ) * s.count u) -
        2 * (∑ u ∈ Finset.range 5, (u : ℤ) * s.count u) := by
    norm_num [w, Finset.sum_range_succ]; ring
  have hweighted : ∀ v ∈ Finset.range 10,
      w v * s.count v = w v * p.cAt v + w v * (if v ≤ 9 then (p.cAt (9 - v) : ℤ) else 0) +
        w v * (if v = 9 then (p.m9 : ℤ) else 0) +
        w v * ((if v + 1 = dmin then (1 : ℤ) else 0) - (if v = dmin then 1 else 0)) +
        w v * ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) := by
    intro v hv
    have hv' := Finset.mem_range.mp hv
    have hm := congrArg (Nat.cast (R := ℤ)) (hM v hv')
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hm
    have hMv : (s.count v : ℤ) = (p.cAt v : ℤ) + (if v ≤ 9 then (p.cAt (9 - v) : ℤ) else 0) +
        (if v = 9 then (p.m9 : ℤ) else 0) +
        ((if v + 1 = dmin then (1 : ℤ) else 0) - (if v = dmin then 1 else 0)) +
        ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) := by
      linarith
    rw [hMv]; ring
  have htot := Finset.sum_congr rfl hweighted
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  have hc_sum : (∑ v ∈ Finset.range 10, w v * p.cAt v) +
      (∑ v ∈ Finset.range 10, w v * (if v ≤ 9 then (p.cAt (9 - v) : ℤ) else 0)) =
      7 * p.c1 + 5 * p.c2 + 3 * p.c3 + p.c4 + p.c5 + 3 * p.c6 + 5 * p.c7 + 7 * p.c8 + 9 * p.c9 := by
    norm_num [w, DiffCount.cAt, Finset.sum_range_succ]; ring
  have hm9_sum : ∑ v ∈ Finset.range 10, w v * (if v = 9 then (p.m9 : ℤ) else 0) = 9 * p.m9 := by
    norm_num [w, Finset.sum_range_succ]
  have hdmin_sum : ∑ v ∈ Finset.range 10, w v * ((if v + 1 = dmin then (1 : ℤ) else 0) - (if v = dmin then 1 else 0)) =
      w (dmin - 1) - w dmin := by
    interval_cases dmin <;> norm_num [w, Finset.sum_range_succ]
  have hdmax_sum : ∑ v ∈ Finset.range 10, w v * ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) =
      w (10 - dmax) - w (9 - dmax) := by
    interval_cases dmax <;> norm_num [w, Finset.sum_range_succ]
  have hw_min : w (dmin - 1) - w dmin = if dmin ≤ 4 then (1 : ℤ) else if dmin = 5 then -9 else -1 := by
    interval_cases dmin <;> norm_num [w]
  have hw_max : w (10 - dmax) - w (9 - dmax) = if dmax ≤ 4 then (1 : ℤ) else if dmax = 5 then 9 else -1 := by
    interval_cases dmax <;> norm_num [w]
  rw [htot] at hsum_w
  rw [← htd] at hsum_w
  linarith

private theorem count_at_eq (s : List ℕ) (p : DiffCount) (dmax dmin v : ℕ)
    (hM : ∀ u < 10, s.count u + (if u = dmin then 1 else 0) + (if u + dmax = 9 then 1 else 0) =
      p.cAt u + (if u ≤ 9 then p.cAt (9 - u) else 0) + (if u = 9 then p.m9 else 0) +
        (if u + 1 = dmin then 1 else 0) + (if u + dmax = 10 then 1 else 0))
    (hv : v < 10) (h1 : v ≠ dmin) (h2 : v + dmax ≠ 9) (h3 : v + 1 ≠ dmin) (h4 : v + dmax ≠ 10) :
    s.count v = p.cAt v + p.cAt (9 - v) + (if v = 9 then p.m9 else 0) := by
  have := hM v hv
  simp only [h1, h2, h3, h4, show v ≤ 9 by omega, ↓reduceIte, add_zero] at this
  exact this

private theorem count_zero_of_hM (s : List ℕ) (p : DiffCount) (dmax dmin : ℕ)
    (hmin1 : 1 ≤ dmin) (hmax8 : dmax ≤ 8) (hc9_0 : p.c9 = 0)
    (hM : ∀ u < 10, s.count u + (if u = dmin then 1 else 0) + (if u + dmax = 9 then 1 else 0) =
      p.cAt u + (if u ≤ 9 then p.cAt (9 - u) else 0) + (if u = 9 then p.m9 else 0) +
        (if u + 1 = dmin then 1 else 0) + (if u + dmax = 10 then 1 else 0)) :
    s.count 0 = if dmin = 1 then 1 else 0 := by
  have := hM 0 (by omega)
  have ha : ¬((0 : ℕ) = dmin) := by omega
  have hd : ((0 : ℕ) + 1 = dmin) ↔ dmin = 1 := by omega
  simp only [ha, hd, show (0 : ℕ) ≤ 9 by omega, show ¬((0 : ℕ) = 9) by omega,
    ↓reduceIte, add_zero, zero_add, Nat.sub_zero, DiffCount.cAt, hc9_0] at this
  have hmax9 : ¬(dmax = 9) := by omega
  have hmax10 : ¬(dmax = 10) := by omega
  simp only [hmax9, hmax10, ↓reduceIte, add_zero] at this
  exact this

private theorem count_nine_of_hM (s : List ℕ) (p : DiffCount) (dmax dmin : ℕ)
    (hmin9 : dmin ≤ 9) (hmax2 : 2 ≤ dmax) (hc9_0 : p.c9 = 0)
    (hM : ∀ u < 10, s.count u + (if u = dmin then 1 else 0) + (if u + dmax = 9 then 1 else 0) =
      p.cAt u + (if u ≤ 9 then p.cAt (9 - u) else 0) + (if u = 9 then p.m9 else 0) +
        (if u + 1 = dmin then 1 else 0) + (if u + dmax = 10 then 1 else 0))
    (hdmin9 : dmin ≠ 9) :
    s.count 9 = p.m9 := by
  have := hM 9 (by omega)
  have ha : ¬((9 : ℕ) = dmin) := hdmin9.symm
  have hb : ¬((9 : ℕ) + dmax = 9) := by omega
  have hc : ¬((9 : ℕ) + 1 = dmin) := by omega
  have hd : ¬((9 : ℕ) + dmax = 10) := by omega
  simp only [ha, hb, hc, hd, show (9 : ℕ) ≤ 9 by omega, ↓reduceIte, add_zero, Nat.sub_self,
    DiffCount.cAt, hc9_0, zero_add] at this
  exact this

private theorem L4_eq_r_of_ne5 (s : List ℕ) (p : DiffCount) (dmax dmin : ℕ)
    (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 8) (hmax2 : 2 ≤ dmax) (hmax8 : dmax ≤ 8) (hc9_0 : p.c9 = 0)
    (hdmin5 : dmin ≠ 5) (hdmax5 : dmax ≠ 5)
    (hM : ∀ u < 10, s.count u + (if u = dmin then 1 else 0) + (if u + dmax = 9 then 1 else 0) =
      p.cAt u + (if u ≤ 9 then p.cAt (9 - u) else 0) + (if u = 9 then p.m9 else 0) +
        (if u + 1 = dmin then 1 else 0) + (if u + dmax = 10 then 1 else 0)) :
    L s 4 = p.r := by
  have hsub : ∀ v ∈ Finset.range 5,
      (s.count v : ℤ) = (p.cAt v + p.cAt (9 - v)) +
        ((if v + 1 = dmin then (1 : ℤ) else 0) - (if v = dmin then 1 else 0)) +
        ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) := by
    intro v hv; have hv' := Finset.mem_range.mp hv
    have hm := congrArg (Nat.cast (R := ℤ)) (hM v (by omega))
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      show v ≤ 9 by omega, show v ≠ 9 by omega, ↓reduceIte, add_zero] at hm
    linarith
  have hsum := Finset.sum_congr rfl hsub
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hc : ∑ v ∈ Finset.range 5, ((p.cAt v : ℤ) + p.cAt (9 - v)) = p.r := by
    norm_num [Finset.sum_range_succ, DiffCount.cAt, DiffCount.r, hc9_0]; ring
  have hd1 : ∑ v ∈ Finset.range 5, ((if v + 1 = dmin then (1 : ℤ) else 0) - (if v = dmin then 1 else 0)) =
      if dmin = 5 then 1 else 0 := by
    interval_cases dmin <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num
  have hd2 : ∑ v ∈ Finset.range 5, ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) =
      if dmax = 5 then -1 else 0 := by
    interval_cases dmax <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num
  rw [hc, hd1, hd2, if_neg hdmin5, if_neg hdmax5] at hsum
  have hL : (L s 4 : ℤ) = ∑ v ∈ Finset.range 5, (s.count v : ℤ) := by
    rw [L]; push_cast; rfl
  have hLz : (L s 4 : ℤ) = p.r := by linarith
  exact_mod_cast hLz

def InClass (p : DiffCount) : Prop :=
  (∃ x ≥ 1, p = ⟨0, 0, 0, 0, x, 0, 0, 0, 0, x⟩) ∨
  (∃ y : ℕ, p = ⟨0, 1, y, 0, 0, 1, 0, 0, 0, 0⟩) ∨
  (∃ x ≥ 1, ∃ y : ℕ, p = ⟨0, x, y, x, 0, x, 0, x, 0, x⟩) ∨
  (∃ x ≥ 1, ∃ y ≥ 1, p = ⟨0, x + y, y, x + y, y, x, 2 * y, x, 0, x + 2 * y⟩) ∨
  (∃ u ≥ 1, ∃ x ≥ 1, ∃ y z : ℕ, p = ⟨x, z, y, z, x, z, x, z, u, z⟩)

theorem completeness_case_nine (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hc9 : 1 ≤ p.c9) (dmin : ℕ) (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hcmin : 1 ≤ p.cAt dmin)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 9 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 9 = 10 then 1 else 0)) :
    InClass p := by
  have hr : 1 ≤ p.r := by unfold DiffCount.r; omega
  have hM0 : s.count 0 + 1 = p.c9 + (if dmin = 1 then 1 else 0) := by
    have := hM 0 (by omega)
    have ha : ¬((0 : ℕ) = dmin) := by omega
    have hb : (0 : ℕ) + 9 = 9 := rfl
    have hc : ¬((0 : ℕ) + 9 = 10) := by omega
    have hd : ((0 : ℕ) + 1 = dmin) ↔ dmin = 1 := by omega
    simp only [ha, hb, hc, hd, show (0 : ℕ) ≤ 9 by omega, show ¬((0 : ℕ) = 9) by omega,
      ↓reduceIte, add_zero, zero_add, Nat.sub_zero, DiffCount.cAt] at this
    exact this
  have hc9_le_L0 : p.c9 ≤ s.count 0 := by
    have hi : p.c9 - 1 < p.r := by unfold DiffCount.r; omega
    by_contra hnot
    have h1 : L s 0 ≤ p.c9 - 1 := by rw [L_zero]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 9) (a := 1) (b := 9) (i := p.c9 - 1)
      (by omega) (by omega) hi (Or.inr (by simpa using h1)) (Or.inl rfl) (by omega)
    simp [DiffCount.C] at hq
    omega
  have hdmin1 : dmin = 1 := by
    by_contra hne
    simp [hne] at hM0
    omega
  subst hdmin1
  have hc1 : 1 ≤ p.c1 := by simpa [DiffCount.cAt] using hcmin
  have hcnt0 : s.count 0 = p.c9 := by simp only [↓reduceIte] at hM0; omega
  have hcnt1 : s.count 1 = p.c1 + p.c8 := by
    have := hM 1 (by omega)
    simp [DiffCount.cAt] at this
    omega
  have hcnt2 : s.count 2 = p.c2 + p.c7 := by
    have := count_at_eq s p 9 1 2 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt3 : s.count 3 = p.c3 + p.c6 := by
    have := count_at_eq s p 9 1 3 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt4 : s.count 4 = p.c4 + p.c5 := by
    have := count_at_eq s p 9 1 4 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt5 : s.count 5 = p.c5 + p.c4 := by
    have := count_at_eq s p 9 1 5 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt6 : s.count 6 = p.c6 + p.c3 := by
    have := count_at_eq s p 9 1 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt7 : s.count 7 = p.c7 + p.c2 := by
    have := count_at_eq s p 9 1 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt8 : s.count 8 = p.c8 + p.c1 := by
    have := count_at_eq s p 9 1 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt9 : s.count 9 = p.c9 + p.m9 := by
    have := count_at_eq s p 9 1 9 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hL4 : L s 4 = p.r := by
    rw [L_four, hcnt0, hcnt1, hcnt2, hcnt3, hcnt4]; unfold DiffCount.r; omega
  have hm9_le_c8 : p.m9 ≤ p.c8 := by
    by_contra hgt
    have hi : p.c9 + p.c8 < p.r := by unfold DiffCount.r; omega
    have h1 : p.c9 + p.c8 < L s 1 := by rw [L_one, hcnt0, hcnt1]; omega
    have h2 : p.c9 + p.c8 < R s 9 := by rw [R_nine, hcnt9]; omega
    have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 8) (a := 1) (b := 9) (i := p.c9 + p.c8)
      (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C] at hq
  have hc8_le_m9 : p.c8 ≤ p.m9 := by
    have hi : p.c9 + p.m9 < p.r := by unfold DiffCount.r; omega
    have ha : L s 0 ≤ p.c9 + p.m9 := by rw [L_zero, hcnt0]; omega
    have hb9 : R s 9 ≤ p.c9 + p.m9 := by rw [R_nine, hcnt9]
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 8) (a := 1) (b := 8) (i := p.c9 + p.m9)
      (by omega) (by omega) hi (Or.inr (by simpa using ha)) (Or.inr (by simpa using hb9)) (by omega)
    simp [DiffCount.C] at hq
    omega
  have hm9_eq : p.m9 = p.c8 := by omega
  have hc1_le_c7 : p.c1 ≤ p.c7 := by
    by_contra hgt
    have hi : p.c9 + p.c8 + p.c7 < p.r := by unfold DiffCount.r; omega
    have h1 : p.c9 + p.c8 + p.c7 < L s 1 := by rw [L_one, hcnt0, hcnt1]; omega
    have h2 : p.c9 + p.c8 + p.c7 < R s 8 := by rw [R_eight, hcnt8, hcnt9, hm9_eq]; omega
    have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 7) (a := 1) (b := 8)
      (i := p.c9 + p.c8 + p.c7) (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C] at hq
  have hc7_le_c1 : p.c7 ≤ p.c1 := by
    have hi : p.c9 + p.c8 + p.c1 < p.r := by unfold DiffCount.r; omega
    have ha : L s 1 ≤ p.c9 + p.c8 + p.c1 := by rw [L_one, hcnt0, hcnt1]; omega
    have hb : R s 9 ≤ p.c9 + p.c8 + p.c1 := by rw [R_nine, hcnt9, hm9_eq]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 7) (a := 2) (b := 8)
      (i := p.c9 + p.c8 + p.c1) (by omega) (by omega) hi
      (Or.inr (by simpa using ha)) (Or.inr (by simpa using hb)) (by omega)
    simp [DiffCount.C] at hq
    omega
  have hc7_eq : p.c7 = p.c1 := by omega
  have hC2_val : p.C 2 = p.r - p.c1 := by simp [DiffCount.C, DiffCount.r]
  have hR6_val : R s 6 = p.r + p.c8 - (p.c4 + p.c5) := by
    rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9, hm9_eq]; unfold DiffCount.r; omega
  have hL3_val : L s 3 = p.r - (p.c4 + p.c5) := by
    rw [L_three, hcnt0, hcnt1, hcnt2, hcnt3]; unfold DiffCount.r; omega
  have hR6_le_C2 : R s 6 ≤ p.C 2 := by
    have hi : p.C 2 < p.r := by rw [hC2_val]; omega
    have h1 : p.C 2 < L s 4 := by rw [hL4, hC2_val]; omega
    have hC1 : p.C 1 = p.r := rfl
    have hq := quantile_at_diff s hs_sort hs_lt p n hs_len hp_len hdiff (v := 1) (a := 4) (i := p.C 2)
      (by omega) (by omega) hi (by rw [hC2_val]) h1
    simpa using hq
  have hC2_le_R6 : p.C 2 ≤ R s 6 := by
    have hR6_lt : R s 6 < p.r := by rw [hR6_val]; unfold DiffCount.r; omega
    have ha : L s 3 ≤ R s 6 := by rw [hL3_val, hR6_val]; unfold DiffCount.r; omega
    exact quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 2) (a := 4) (b := 5) (i := R s 6)
      (by omega) (by omega) hR6_lt (Or.inr (by simpa using ha)) (Or.inr le_rfl) (by omega)
  have hc45_eq : p.c4 + p.c5 = p.c8 + p.c1 := by
    unfold DiffCount.r at hC2_val hR6_val; omega
  have hmid_5 : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 5 := by
    intro j hj1 hj2
    have hlen_s : s.length = 2 * p.r + p.m9 := by rw [hs_len, ← hp_len]; rfl
    have hjs : j < s.length := by omega
    have hge5 : 5 ≤ s[j]! := by
      by_contra hlt4
      have h4 : s[j]! ≤ 4 := by omega
      rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 4 j hjs, ← L_eq_countP, hL4] at h4
      omega
    have hle5 : s[j]! ≤ 5 := by
      by_contra hgt6
      have h6 : 6 ≤ s[j]! := by omega
      have hidx_rev : s.length - 1 - (s.length - 1 - j) = j := by omega
      have hij : s.length - 1 - j < s.length := by omega
      have hrev := (DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 (s.length - 1 - j) hij).mp
        (by rw [hidx_rev]; exact h6)
      rw [← R_eq_countP s hs_lt] at hrev
      omega
    omega
  have hsum_id : (p.c1 : ℤ) - p.c5 = 3 * ((p.c6 : ℤ) - p.c2) := by
    have hid := pairwise_take_drop_sum_val s hs_sort hs_lt p n hs_len hp_len hdiff hL4 5 hmid_5
    norm_num [Finset.sum_range_succ, hcnt0, hcnt1, hcnt2, hcnt3, hcnt4, hcnt5, hcnt6, hcnt7, hcnt8, hcnt9] at hid
    linarith
  have hL2_val : L s 2 = p.c9 + p.c8 + p.c1 + p.c2 + p.c7 := by
    rw [L_two, hcnt0, hcnt1, hcnt2]; omega
  have hR8_val : R s 8 = p.c9 + p.c8 + p.c8 + p.c1 := by
    rw [R_eight, hcnt8, hcnt9, hm9_eq]; omega
  have hc6_le1 : p.c6 ≤ p.c2 + p.c1 := by
    have hi : L s 2 < p.r := by rw [hL2_val]; unfold DiffCount.r; omega
    have hb : R s 9 ≤ L s 2 := by rw [R_nine, hcnt9, hm9_eq, hL2_val]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 6) (a := 3) (b := 8) (i := L s 2)
      (by omega) (by omega) hi (Or.inr (by simpa using le_rfl)) (Or.inr (by simpa using hb)) (by omega)
    simp [DiffCount.C] at hq
    omega
  have hc6_le2 : p.c6 ≤ p.c8 := by
    have hi : R s 8 < p.r := by rw [hR8_val]; unfold DiffCount.r; omega
    have ha : L s 1 ≤ R s 8 := by rw [L_one, hcnt0, hcnt1, hR8_val]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 6) (a := 2) (b := 7) (i := R s 8)
      (by omega) (by omega) hi (Or.inr (by simpa using ha)) (Or.inr le_rfl) (by omega)
    simp [DiffCount.C] at hq
    omega
  have hc6_ge : min p.c8 (p.c2 + p.c1) ≤ p.c6 := by
    by_contra hlt
    have hi : p.c9 + p.c8 + p.c7 + p.c6 < p.r := by unfold DiffCount.r; omega
    have h1 : p.c9 + p.c8 + p.c7 + p.c6 < L s 2 := by omega
    have h2 : p.c9 + p.c8 + p.c7 + p.c6 < R s 8 := by omega
    have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 6) (a := 2) (b := 8)
      (i := p.c9 + p.c8 + p.c7 + p.c6) (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C] at hq
  have hc8_le_c21 : p.c8 ≤ p.c2 + p.c1 := by
    by_contra hgt
    have : p.c6 = p.c2 + p.c1 := by omega
    linarith
  have hc6_eq : p.c6 = p.c8 := by omega
  have hL3_val2 : L s 3 = p.r - p.c1 - p.c8 := by
    rw [hL3_val]; omega
  have hL3_pos : 1 ≤ L s 3 := by
    rw [L_three, hcnt0, hcnt1, hcnt2, hcnt3]; omega
  have hc2_le_c8 : p.c2 ≤ p.c8 := by
    have hi : L s 3 - 1 < p.r := by rw [hL3_val2]; omega
    have h1 : L s 3 - 1 < L s 3 := by omega
    have h2 : L s 3 - 1 < R s 6 := by rw [hR6_val, hL3_val2]; omega
    have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 3) (a := 3) (b := 6)
      (i := L s 3 - 1) (by omega) (by omega) hi h1 h2 (by omega)
    simp only [DiffCount.C] at hq
    rw [hL3_val2] at hq
    unfold DiffCount.r at hq
    omega
  have hc8_le_c2 : p.c8 ≤ p.c2 := by
    have hi : L s 3 < p.r := by rw [hL3_val2]; omega
    have hb : R s 7 ≤ L s 3 := by
      rw [R_seven, hcnt7, hcnt8, hcnt9, hm9_eq, hc7_eq, hL3_val2]; unfold DiffCount.r; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 3) (a := 4) (b := 6) (i := L s 3)
      (by omega) (by omega) hi (Or.inr (by simpa using le_rfl)) (Or.inr (by simpa using hb)) (by omega)
    simp only [DiffCount.C] at hq
    rw [hL3_val2] at hq
    unfold DiffCount.r at hq
    omega
  have hc2_eq : p.c2 = p.c8 := by omega
  have hc5_eq : p.c5 = p.c1 := by omega
  have hc4_eq : p.c4 = p.c8 := by omega
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p.c9, hc9, p.c1, hc1, p.c3, p.c8, ?_⟩)))
  cases p
  simp_all only [DiffCount.mk.injEq]

-- Case B1 modular helpers (dmax <= 8, m9 = 0)
private theorem b1_dmin_ne5 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (dmax : ℕ) (hmax5 : 5 ≤ dmax) (hmax8 : dmax ≤ 8) (hcmax : 1 ≤ p.cAt dmax)
    (habove : ∀ v, dmax < v → p.cAt v = 0) (hcmin : 1 ≤ p.cAt 5)
    (hbelow : ∀ v, 1 ≤ v → v < 5 → p.cAt v = 0) (hm9_0 : p.m9 = 0)
    (hM : ∀ v < 10, s.count v + (if v = 5 then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = 5 then 1 else 0) + (if v + dmax = 10 then 1 else 0)) :
    False := by
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
  have hc3_0 : p.c3 = 0 := hbelow 3 (by omega) (by omega)
  have hc4_0 : p.c4 = 0 := hbelow 4 (by omega) (by omega)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hcnt9 : s.count 9 = 0 := by
    rw [count_nine_of_hM s p dmax 5 (by omega) (by omega) hc9_0 hM (by omega), hm9_0]
  have hcnt0 : s.count 0 = 0 := by
    rw [count_zero_of_hM s p dmax 5 (by omega) hmax8 hc9_0 hM]; simp
  by_cases hd5 : dmax = 5
  · subst hd5
    have hc6_0 : p.c6 = 0 := habove 6 (by omega)
    have hc7_0 : p.c7 = 0 := habove 7 (by omega)
    have hc8_0 : p.c8 = 0 := habove 8 (by omega)
    have h1 := count_at_eq s p 5 5 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := count_at_eq s p 5 5 2 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 := count_at_eq s p 5 5 3 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h6 := count_at_eq s p 5 5 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h7 := count_at_eq s p 5 5 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h8 := count_at_eq s p 5 5 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc1_0, hc2_0, hc3_0, hc6_0, hc7_0, hc8_0] at h1 h2 h3 h6 h7 h8
    have hL3 : L s 3 = 0 := by rw [L_three, hcnt0, h1, h2, h3]
    have hR6 : R s 6 = 0 := by rw [R_six, h6, h7, h8, hcnt9]
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 5) (a := 4) (b := 5) (i := 0)
      (by omega) (by omega) hr (Or.inr (by simpa using hL3)) (Or.inr (by simpa using hR6)) (by omega)
    have hc5 : 1 ≤ p.c5 := hcmin
    simp [DiffCount.C, DiffCount.r, hc1_0, hc2_0, hc3_0, hc4_0, hc6_0, hc7_0, hc8_0, hc9_0] at hq
    omega
  · have h68 : dmax = 6 ∨ dmax = 7 ∨ dmax = 8 := by omega
    have hsub : ∀ v ∈ Finset.range 5,
        (s.count v : ℤ) = (p.cAt v + p.cAt (9 - v)) +
          ((if v + 1 = 5 then (1 : ℤ) else 0) - (if v = 5 then 1 else 0)) +
          ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) := by
      intro v hv; have hv' := Finset.mem_range.mp hv
      have hm := congrArg (Nat.cast (R := ℤ)) (hM v (by omega))
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        show v ≤ 9 by omega, show v ≠ 9 by omega, ↓reduceIte, add_zero] at hm
      linarith
    have hsum := Finset.sum_congr rfl hsub
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hc : ∑ v ∈ Finset.range 5, ((p.cAt v : ℤ) + p.cAt (9 - v)) = p.r := by
      norm_num [Finset.sum_range_succ, DiffCount.cAt, DiffCount.r, hc9_0]; ring
    have hd1 : ∑ v ∈ Finset.range 5, ((if v + 1 = 5 then (1 : ℤ) else 0) - (if v = 5 then 1 else 0)) = 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have hd2 : ∑ v ∈ Finset.range 5, ((if v + dmax = 10 then (1 : ℤ) else 0) - (if v + dmax = 9 then 1 else 0)) = 0 := by
      rcases h68 with rfl | rfl | rfl <;> (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    have hL4_val : (L s 4 : ℤ) = ∑ v ∈ Finset.range 5, (s.count v : ℤ) := by rw [L]; push_cast; rfl
    have hL4 : L s 4 = p.r + 1 := by rw [hc, hd1, hd2] at hsum; omega
    have hsum_s : L s 4 + R s 5 = s.length := by
      rw [L_eq_countP, R_eq_countP s hs_lt, add_comm, DiffCount.countP_ge_add_countP_le s 5 (by omega)]
    have hR5 : R s 5 = p.r - 1 := by rw [hs_len, ← hp_len] at hsum_s; unfold DiffCount.len at hsum_s; omega
    have hc5 : 1 ≤ p.c5 := hcmin
    have h4 : p.c5 + 1 ≤ s.count 4 := by
      have hm := hM 4 (by omega)
      rcases h68 with rfl | rfl | rfl <;> (norm_num [DiffCount.cAt, hc4_0] at hm; omega)
    have hL3 : L s 3 ≤ p.r - 1 := by
      rw [L_four] at hL4; rw [L_three]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 5) (a := 4) (b := 4) (i := p.r - 1)
      (by omega) (by omega) (by omega) (Or.inr (by simpa using hL3)) (Or.inr (by rw [hR5])) (by omega)
    simp [DiffCount.C, DiffCount.r, hc1_0, hc2_0, hc3_0, hc4_0] at hq
    omega

private theorem b1_dmax_ne5 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (dmin : ℕ) (hmin1 : 1 ≤ dmin) (hmin4 : dmin ≤ 4) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (habove : ∀ v, 5 < v → p.cAt v = 0)
    (hc5 : 1 ≤ p.c5) (hm9_0 : p.m9 = 0)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 5 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 5 = 10 then 1 else 0)) :
    False := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hc6_0 : p.c6 = 0 := habove 6 (by omega)
  have hc7_0 : p.c7 = 0 := habove 7 (by omega)
  have hc8_0 : p.c8 = 0 := habove 8 (by omega)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hcnt9 : s.count 9 = 0 := by
    rw [count_nine_of_hM s p 5 dmin (by omega) (by omega) hc9_0 hM (by omega), hm9_0]
  have hlt5 : dmin = 1 ∨ dmin = 2 ∨ dmin = 3 ∨ dmin = 4 := by omega
  rcases hlt5 with rfl | rfl | rfl | rfl
  · have hc1 : 1 ≤ p.c1 := hcmin
    have m0 := count_zero_of_hM s p 5 1 (by omega) (by omega) hc9_0 hM
    have m8 := count_at_eq s p 5 1 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc8_0] at m0 m8
    have h1 : 0 < L s 0 := by rw [L_zero, m0]; omega
    have h2 : 0 < R s 8 := by rw [R_eight, m8, hcnt9]; omega
    have hq := qL (v := 8) (a := 0) (b := 8) (i := 0) (by omega) (by omega) hr h1 h2 (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq
  · have hc2 : 1 ≤ p.c2 := hcmin
    have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
    have m0 := count_zero_of_hM s p 5 2 (by omega) (by omega) hc9_0 hM
    have m1 := hM 1 (by omega)
    have m7 := count_at_eq s p 5 2 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num [DiffCount.cAt, hc1_0, hc8_0, hc7_0] at m0 m1 m7
    have h1 : 0 < L s 1 := by rw [L_one, m0]; omega
    have h2 : 0 < R s 7 := by rw [R_seven, m7, hcnt9]; have m8 := count_at_eq s p 5 2 8 hM (by omega) (by omega) (by omega) (by omega) (by omega); simp [DiffCount.cAt, hc1_0, hc8_0] at m8; omega
    have hq := qL (v := 6) (a := 1) (b := 7) (i := 0) (by omega) (by omega) hr h1 h2 (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc7_0, hc6_0] at hq
  · have hc3 : 1 ≤ p.c3 := hcmin
    have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
    have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
    have m0 := count_zero_of_hM s p 5 3 (by omega) (by omega) hc9_0 hM
    have m1 := count_at_eq s p 5 3 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m7 := count_at_eq s p 5 3 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m8 := count_at_eq s p 5 3 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc1_0, hc2_0, hc7_0, hc8_0] at m0 m1 m7 m8
    have hL1 : L s 1 = 0 := by rw [L_one, m0, m1]
    have hR7 : R s 7 = 0 := by rw [R_seven, m7, m8, hcnt9]
    have hq := qU (v := 5) (a := 2) (b := 6) (i := 0) (by omega) (by omega) hr
      (Or.inr (by simpa using hL1)) (Or.inr (by simpa using hR7)) (by omega)
    simp [DiffCount.C, DiffCount.r, hc9_0, hc8_0, hc7_0, hc6_0, hc1_0, hc2_0] at hq
    omega
  · have hc4 : 1 ≤ p.c4 := hcmin
    have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
    have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
    have hc3_0 : p.c3 = 0 := hbelow 3 (by omega) (by omega)
    have m0 := count_zero_of_hM s p 5 4 (by omega) (by omega) hc9_0 hM
    have m1 := count_at_eq s p 5 4 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m2 := count_at_eq s p 5 4 2 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m6 := count_at_eq s p 5 4 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m7 := count_at_eq s p 5 4 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have m8 := count_at_eq s p 5 4 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc1_0, hc2_0, hc3_0, hc6_0, hc7_0, hc8_0] at m0 m1 m2 m6 m7 m8
    have hL2 : L s 2 = 0 := by rw [L_two, m0, m1, m2]
    have hR6 : R s 6 = 0 := by rw [R_six, m6, m7, m8, hcnt9]
    have hq := qU (v := 5) (a := 3) (b := 5) (i := 0) (by omega) (by omega) hr
      (Or.inr (by simpa using hL2)) (Or.inr (by simpa using hR6)) (by omega)
    simp [DiffCount.C, DiffCount.r, hc9_0, hc8_0, hc7_0, hc6_0, hc1_0, hc2_0, hc3_0] at hq
    omega

private theorem b1_dmax8_absurd (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (dmin : ℕ) (hmin1 : 1 ≤ dmin) (hmin4 : dmin ≤ 4) (hcmin : 1 ≤ p.cAt dmin)
    (hc8 : 1 ≤ p.c8) (hc9_0 : p.c9 = 0) (hm9_0 : p.m9 = 0)
    (hsum_id : (6 * p.c1 + 3 * p.c2 - 3 * p.c4 - 4 * p.c5 - 3 * p.c6 - 2 * p.c7 - p.c8 : ℤ) = 0)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 8 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 8 = 10 then 1 else 0)) :
    False := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hcnt0 : s.count 0 = if dmin = 1 then 1 else 0 := count_zero_of_hM s p 8 dmin hmin1 (by omega) hc9_0 hM
  have hcnt9 : s.count 9 = 0 := by rw [count_nine_of_hM s p 8 dmin (by omega) (by omega) hc9_0 hM (by omega), hm9_0]
  have hR9_0 : R s 9 = 0 := by rw [R_nine, hcnt9]
  have hc8_le : p.c8 ≤ if dmin = 1 then 1 else 0 := by
    by_cases hp1 : L s 0 < p.r
    · have hq := qU (v := 8) (a := 1) (b := 8) (i := L s 0) (by omega) (by omega) hp1
        (Or.inr le_rfl) (Or.inr (by rw [hR9_0]; omega)) (by omega)
      simp [DiffCount.C, hc9_0, L_zero, hcnt0] at hq; exact hq
    · have hL0_r : p.r ≤ L s 0 := by omega
      rw [L_zero, hcnt0] at hL0_r
      unfold DiffCount.r at hL0_r; split_ifs at hL0_r <;> omega
  have hdmin1 : dmin = 1 := by by_contra hne; simp [hne] at hc8_le; omega
  subst hdmin1
  have hc8_eq1 : p.c8 = 1 := by simp at hc8_le; omega
  have hc1 : 1 ≤ p.c1 := by simpa [DiffCount.cAt] using hcmin
  have hcnt1 : s.count 1 = p.c1 - 1 := by
    have := hM 1 (by omega); simp [DiffCount.cAt, hc8_eq1] at this; omega
  have hcnt2 : s.count 2 = p.c2 + p.c7 + 1 := by
    have := hM 2 (by omega); simp [DiffCount.cAt] at this; omega
  have hcnt3 : s.count 3 = p.c3 + p.c6 := by
    have := count_at_eq s p 8 1 3 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt6 : s.count 6 = p.c6 + p.c3 := by
    have := count_at_eq s p 8 1 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt7 : s.count 7 = p.c7 + p.c2 := by
    have := count_at_eq s p 8 1 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt8 : s.count 8 = 1 + p.c1 := by
    have := count_at_eq s p 8 1 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc8_eq1] using this
  have hL1 : L s 1 = p.c1 := by rw [L_one, hcnt0, hcnt1]; simp; omega
  have hR8 : R s 8 = 1 + p.c1 := by rw [R_eight, hcnt8, hcnt9]; omega
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hC7_le : 1 + p.c7 ≤ p.c1 := by
    have hq := qU (v := 7) (a := 2) (b := 8) (i := p.c1) (by omega) (by omega) (by omega)
      (Or.inr (by rw [hL1])) (Or.inr (by rw [hR9_0]; omega)) (by omega)
    simp [DiffCount.C, hc9_0, hc8_eq1] at hq; exact hq
  have hc1_le : p.c1 ≤ 1 + p.c7 := by
    by_contra hgt
    have hi : 1 + p.c7 < p.r := by omega
    have h1 : 1 + p.c7 < L s 1 := by rw [hL1]; omega
    have h2 : 1 + p.c7 < R s 8 := by rw [hR8]; omega
    have hq := qL (v := 7) (a := 1) (b := 8) (i := 1 + p.c7) (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C, hc9_0, hc8_eq1] at hq
  have hc1_eq : p.c1 = 1 + p.c7 := by omega
  have hL2 : L s 2 = p.c1 + p.c2 + p.c7 + 1 := by rw [L_two, hcnt0, hcnt1, hcnt2]; simp; omega
  have hR7 : R s 7 = L s 2 := by rw [R_seven, hcnt7, hcnt8, hcnt9, hL2]; omega
  have hL2_le_C5 : L s 2 ≤ 1 + p.c7 + p.c6 + p.c5 := by
    have hi : L s 2 - 1 < p.r := by rw [hL2, hr_def]; omega
    have h1 : L s 2 - 1 < L s 2 := by rw [hL2]; omega
    have h2 : L s 2 - 1 < R s 7 := by rw [hR7]; exact h1
    have hq := qL (v := 5) (a := 2) (b := 7) (i := L s 2 - 1) (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C, hc9_0, hc8_eq1] at hq; omega
  have hC4_le_L2 : 1 + p.c7 + p.c6 + p.c5 + p.c4 ≤ L s 2 := by
    by_cases hl : L s 2 < p.r
    · have hq := qU (v := 4) (a := 3) (b := 6) (i := L s 2) (by omega) (by omega) hl
        (Or.inr le_rfl) (Or.inr (by rw [hR7])) (by omega)
      simp [DiffCount.C, hc9_0, hc8_eq1] at hq; exact hq
    · rw [hL2, hr_def] at hl; omega
  have hc4_0 : p.c4 = 0 := by rw [hL2, hc1_eq] at hL2_le_C5 hC4_le_L2; omega
  have hc65_eq : p.c6 + p.c5 = 1 + p.c7 + p.c2 := by rw [hL2, hc1_eq] at hL2_le_C5 hC4_le_L2; omega
  have hc5_eq : p.c5 = 2 + p.c7 := by rw [hc8_eq1, hc1_eq, hc4_0] at hsum_id; omega
  have hL3 : L s 3 = p.r - p.c5 := by rw [L_three, hcnt0, hcnt1, hcnt2, hcnt3, hr_def, hc4_0]; simp; omega
  have hR6 : R s 6 = p.r - p.c5 := by rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9, hr_def, hc4_0, hc8_eq1]; omega
  have hL3_lt : L s 3 < p.r := by rw [hL3, hr_def]; omega
  have hq := qU (v := 2) (a := 4) (b := 5) (i := L s 3) (by omega) (by omega) hL3_lt
    (Or.inr le_rfl) (Or.inr (by rw [hR6, hL3])) (by omega)
  simp [DiffCount.C, hr_def] at hq
  omega

theorem completeness_case_b1 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (dmax dmin : ℕ) (hmax2 : 2 ≤ dmax) (hmax8 : dmax ≤ 8) (hcmax : 1 ≤ p.cAt dmax)
    (habove : ∀ v, dmax < v → p.cAt v = 0)
    (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (hmindmax : dmin ≤ dmax)
    (hm9_0 : p.m9 = 0)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0)) :
    InClass p := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hdmin_ne5 : dmin ≠ 5 := by
    intro h5; subst h5
    exact b1_dmin_ne5 s hs_sort hs_lt p n hs_len hp_len hr hdiff dmax hmindmax hmax8 hcmax habove hcmin hbelow hm9_0 hM
  have hdmax_ne5 : dmax ≠ 5 := by
    intro h5; subst h5
    exact b1_dmax_ne5 s hs_sort hs_lt p n hs_len hp_len hr hdiff dmin hmin1 (by omega) hcmin hbelow habove
      (by simpa [DiffCount.cAt] using hcmax) hm9_0 hM
  have hL4 : L s 4 = p.r := L4_eq_r_of_ne5 s p dmax dmin hmin1 (by omega) hmax2 hmax8 hc9_0 hdmin_ne5 hdmax_ne5 hM
  have hsum_id := universal_sum_identity s hs_sort hs_lt p n hs_len hp_len hdiff hL4 5
    (fun j hj1 hj2 => by omega) dmax dmin hmin1 hmin9 (by omega) (by omega) hM
  rw [hm9_0] at hsum_id
  have hdmax_ge6 : 6 ≤ dmax := by
    by_contra hlt6
    have hdmax4 : dmax ≤ 4 := by omega
    have hdmin4 : dmin ≤ 4 := by omega
    have hc58 : p.c5 = 0 ∧ p.c6 = 0 ∧ p.c7 = 0 ∧ p.c8 = 0 :=
      ⟨habove 5 (by omega), habove 6 (by omega), habove 7 (by omega), habove 8 (by omega)⟩
    simp [hdmin4, hdmax4, hc58.1, hc58.2.1, hc58.2.2.1, hc58.2.2.2] at hsum_id
    omega
  have hdmin_le4 : dmin ≤ 4 := by
    by_contra hgt4
    have hc14 : p.c1 = 0 ∧ p.c2 = 0 ∧ p.c3 = 0 ∧ p.c4 = 0 :=
      ⟨hbelow 1 (by omega) (by omega), hbelow 2 (by omega) (by omega),
       hbelow 3 (by omega) (by omega), hbelow 4 (by omega) (by omega)⟩
    simp [show ¬(dmin ≤ 4) by omega, show ¬(dmax ≤ 4) by omega, hdmin_ne5, hdmax_ne5,
      hc14.1, hc14.2.1, hc14.2.2.1, hc14.2.2.2] at hsum_id
    omega
  norm_num [hdmin_le4, show ¬(dmax ≤ 4) by omega, hdmin_ne5, hdmax_ne5] at hsum_id
  have hsum_clean : (6 * p.c1 + 3 * p.c2 - 3 * p.c4 - 4 * p.c5 - 3 * p.c6 - 2 * p.c7 - p.c8 : ℤ) = 0 := by
    linarith
  have hdmax_ne8 : dmax ≠ 8 := by
    intro h8; subst h8
    exact b1_dmax8_absurd s hs_sort hs_lt p n hs_len hp_len hr hdiff dmin hmin1 hdmin_le4 hcmin
      (by simpa [DiffCount.cAt] using hcmax) hc9_0 hm9_0 hsum_clean hM
  have hcnt0 : s.count 0 = if dmin = 1 then 1 else 0 := count_zero_of_hM s p dmax dmin hmin1 hmax8 hc9_0 hM
  have hcnt9 : s.count 9 = 0 := by
    rw [count_nine_of_hM s p dmax dmin (by omega) hmax2 hc9_0 hM (by omega), hm9_0]
  have hdmax_ne7 : dmax ≠ 7 := by
    intro h7; subst h7
    have hc7 : 1 ≤ p.c7 := hcmax
    have hc8_0 : p.c8 = 0 := habove 8 (by omega)
    by_cases hd1 : dmin = 1
    · subst hd1
      have hc1 : 1 ≤ p.c1 := by simpa [DiffCount.cAt] using hcmin
      have hcnt8 := count_at_eq s p 7 1 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
      simp [DiffCount.cAt, hc8_0] at hcnt8
      have h1 : 0 < L s 0 := by rw [L_zero, hcnt0]; simp
      have h2 : 0 < R s 8 := by rw [R_eight, hcnt8, hcnt9]; omega
      have hq := qL (v := 8) (a := 0) (b := 8) (i := 0) (by omega) (by omega) hr h1 h2 (by omega)
      simp [DiffCount.C, hc9_0, hc8_0] at hq
    · have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
      have hcnt8 := count_at_eq s p 7 dmin 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
      simp [DiffCount.cAt, hc8_0, hc1_0] at hcnt8
      have hL0_0 : L s 0 = 0 := by rw [L_zero, hcnt0, if_neg hd1]
      have hR8_0 : R s 8 = 0 := by rw [R_eight, hcnt8, hcnt9]
      have hq := qU (v := 7) (a := 1) (b := 7) (i := 0) (by omega) (by omega) hr
        (Or.inr (by simpa using hL0_0)) (Or.inr (by simpa using hR8_0)) (by omega)
      simp [DiffCount.C, hc9_0, hc8_0] at hq
      omega
  have hdmax6 : dmax = 6 := by omega
  subst hdmax6
  have hc8_0 : p.c8 = 0 := habove 8 (by omega)
  have hc7_0 : p.c7 = 0 := habove 7 (by omega)
  have hc6 : 1 ≤ p.c6 := by simpa [DiffCount.cAt] using hcmax
  have hdmin_ne1 : dmin ≠ 1 := by
    intro h1; subst h1
    have hc1 : 1 ≤ p.c1 := by simpa [DiffCount.cAt] using hcmin
    have hcnt8 := count_at_eq s p 6 1 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc8_0] at hcnt8
    have h1a : 0 < L s 0 := by rw [L_zero, hcnt0]; simp
    have h2a : 0 < R s 8 := by rw [R_eight, hcnt8, hcnt9]; omega
    have hq := qL (v := 8) (a := 0) (b := 8) (i := 0) (by omega) (by omega) hr h1a h2a (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hcnt8 : s.count 8 = 0 := by
    have := count_at_eq s p 6 dmin 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc8_0, hc1_0] using this
  have hR8_0 : R s 8 = 0 := by rw [R_eight, hcnt8, hcnt9]
  have hdmin2 : dmin = 2 := by
    by_contra hne2
    have h34 : dmin = 3 ∨ dmin = 4 := by omega
    have hL1_0 : L s 1 = 0 := by
      rw [L_one, hcnt0, if_neg hdmin_ne1]
      rcases h34 with rfl | rfl
      · have m1 := count_at_eq s p 6 3 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
        simp [DiffCount.cAt, hc1_0, hc8_0] at m1; omega
      · have m1 := count_at_eq s p 6 4 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
        simp [DiffCount.cAt, hc1_0, hc8_0] at m1; omega
    have hq := qU (v := 6) (a := 2) (b := 7) (i := 0) (by omega) (by omega) hr
      (Or.inr (by simpa using hL1_0)) (Or.inr (by simpa using hR8_0)) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc7_0] at hq
    omega
  subst hdmin2
  have hc2 : 1 ≤ p.c2 := by simpa [DiffCount.cAt] using hcmin
  have hcnt1 : s.count 1 = 1 := by
    have := hM 1 (by omega); simp [DiffCount.cAt, hc1_0, hc8_0] at this; exact this
  have hcnt2 : s.count 2 = p.c2 - 1 := by
    have := hM 2 (by omega); simp [DiffCount.cAt, hc7_0] at this; omega
  have hcnt3 : s.count 3 = p.c3 + p.c6 - 1 := by
    have := hM 3 (by omega); simp [DiffCount.cAt] at this; omega
  have hcnt6 : s.count 6 = p.c6 + p.c3 := by
    have := count_at_eq s p 6 2 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt7 : s.count 7 = p.c2 := by
    have := count_at_eq s p 6 2 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc7_0] using this
  have hL1 : L s 1 = 1 := by rw [L_one, hcnt0, hcnt1]; simp
  have hc6_le1 : p.c6 ≤ 1 := by
    by_cases h1r : 1 < p.r
    · have hq := qU (v := 6) (a := 2) (b := 7) (i := 1) (by omega) (by omega) h1r
        (Or.inr (by rw [hL1])) (Or.inr (by rw [hR8_0]; omega)) (by omega)
      simp [DiffCount.C, hc9_0, hc8_0, hc7_0] at hq; exact hq
    · unfold DiffCount.r at h1r; omega
  have hc6_eq1 : p.c6 = 1 := by omega
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hL3 : L s 3 = p.r - (p.c4 + p.c5 + 1) := by
    rw [L_three, hcnt0, hcnt1, hcnt2, hcnt3, hr_def, hc6_eq1]; simp; omega
  have hR6 : R s 6 = p.r - (p.c4 + p.c5) := by
    rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9, hr_def, hc6_eq1, hc7_0, hc8_0, hc1_0]; omega
  have hc45_0 : p.c4 + p.c5 = 0 := by
    by_contra hne
    have hi : R s 6 < p.r := by rw [hR6, hr_def]; omega
    have ha : L s 3 ≤ R s 6 := by rw [hL3, hR6, hr_def]; omega
    have hq := qU (v := 2) (a := 4) (b := 5) (i := R s 6) (by omega) (by omega) hi
      (Or.inr (by simpa using ha)) (Or.inr le_rfl) (by omega)
    simp [DiffCount.C, hr_def, hc1_0] at hq; omega
  have hc4_0 : p.c4 = 0 := by omega
  have hc5_0 : p.c5 = 0 := by omega
  rw [hc1_0, hc4_0, hc5_0, hc6_eq1, hc7_0, hc8_0] at hsum_clean
  have hc2_eq1 : p.c2 = 1 := by omega
  refine Or.inr (Or.inl ⟨p.c3, ?_⟩)
  cases p
  simp_all only [DiffCount.mk.injEq]

-- Case B2 modular helpers (dmax <= 8, 1 <= m9)
private theorem b2_dmax5 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmin : ℕ) (hmin2 : 2 ≤ dmin) (hmin5 : dmin ≤ 5) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (habove : ∀ v, 5 < v → p.cAt v = 0)
    (hc5 : 1 ≤ p.c5) (hm9_pos : 1 ≤ p.m9) (hL3_0 : L s 3 = 0)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 5 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 5 = 10 then 1 else 0)) :
    InClass p := by
  have hc6_0 : p.c6 = 0 := habove 6 (by omega)
  have hc7_0 : p.c7 = 0 := habove 7 (by omega)
  have hc8_0 : p.c8 = 0 := habove 8 (by omega)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hcnt0 : s.count 0 = 0 := by rw [count_zero_of_hM s p 5 dmin (by omega) (by omega) hc9_0 hM]; simp [show dmin ≠ 1 by omega]
  have hcnt9 : s.count 9 = p.m9 := count_nine_of_hM s p 5 dmin (by omega) (by omega) hc9_0 hM (by omega)
  have hdmin5 : dmin = 5 := by
    by_contra hne
    have h234 : dmin = 2 ∨ dmin = 3 ∨ dmin = 4 := by omega
    rcases h234 with rfl | rfl | rfl
    · have m1 := hM 1 (by omega); simp [DiffCount.cAt, hc1_0, hc8_0] at m1
      rw [L_three] at hL3_0; omega
    · have m2 := hM 2 (by omega); simp [DiffCount.cAt, hc7_0] at m2
      rw [L_three] at hL3_0; omega
    · have m3 := hM 3 (by omega); simp [DiffCount.cAt, hc6_0] at m3
      rw [L_three] at hL3_0; omega
  subst hdmin5
  have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
  have hc3_0 : p.c3 = 0 := hbelow 3 (by omega) (by omega)
  have hc4_0 : p.c4 = 0 := hbelow 4 (by omega) (by omega)
  have hcnt4 : s.count 4 = p.c5 := by have := hM 4 (by omega); simp [DiffCount.cAt, hc4_0] at this; exact this
  have hcnt5 : s.count 5 = p.c5 := by have := hM 5 (by omega); simp [DiffCount.cAt, hc4_0] at this; exact this
  have hcnt6 : s.count 6 = 0 := by
    have := count_at_eq s p 5 5 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc6_0, hc3_0] using this
  have hcnt7 : s.count 7 = 0 := by
    have := count_at_eq s p 5 5 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc7_0, hc2_0] using this
  have hcnt8 : s.count 8 = 0 := by
    have := count_at_eq s p 5 5 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc8_0, hc1_0] using this
  have hL4 : L s 4 = p.c5 := by
    have h1 := count_at_eq s p 5 5 1 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := count_at_eq s p 5 5 2 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 := count_at_eq s p 5 5 3 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [DiffCount.cAt, hc1_0, hc2_0, hc3_0, hc6_0, hc7_0, hc8_0] at h1 h2 h3
    rw [L_four, hcnt0, h1, h2, h3, hcnt4]; omega
  have hr_eq : p.r = p.c5 := by unfold DiffCount.r; omega
  have hc5_le_m9 : p.c5 ≤ p.m9 := by
    by_contra hgt
    have hi : p.m9 < p.r := by omega
    have hR6 : R s 6 ≤ p.m9 := by rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9]; omega
    have hq := quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 5) (a := 4) (b := 5) (i := p.m9)
      (by omega) (by omega) hi (Or.inr (by rw [hL3_0]; omega)) (Or.inr (by simpa using hR6)) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc7_0, hc6_0] at hq; omega
  have hm9_eq : p.m9 = p.c5 := by
    by_contra hne
    have hm2 : 2 ≤ p.m9 := by omega
    have hm_eq := hmid0 hm2
    have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
    have hs_r9 : s[n - 1 - p.r]! = 9 := by
      have hge : 9 ≤ s[n - 1 - p.r]! := by
        rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 9 p.r hpr_lt, ← R_eq_countP s hs_lt, R_nine, hcnt9]
        omega
      have hnr : n - 1 - p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
      have hmem : s[n - 1 - p.r]! ∈ s := by rw [getElem!_pos s _ hnr]; exact List.getElem_mem _
      have := hs_lt _ hmem; omega
    have hs_r5 : s[p.r]! ≤ 5 := by
      rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 p.r hpr_lt, ← L_eq_countP, L_five, hL4, hcnt5, hr_eq]
      omega
    omega
  refine Or.inl ⟨p.c5, hc5, ?_⟩
  cases p
  simp_all only [DiffCount.mk.injEq]

private theorem b2_dmax6_absurd (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmin : ℕ) (hmin2 : 2 ≤ dmin) (hmin6 : dmin ≤ 6) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (habove : ∀ v, 6 < v → p.cAt v = 0)
    (hc6 : 1 ≤ p.c6) (hm9_pos : 1 ≤ p.m9) (hL2_0 : L s 2 = 0)
    (hL4_fn : dmin ≠ 5 → L s 4 = p.r)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 6 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 6 = 10 then 1 else 0)) :
    False := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hc8_0 : p.c8 = 0 := habove 8 (by omega)
  have hc7_0 : p.c7 = 0 := habove 7 (by omega)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hcnt0 : s.count 0 = 0 := by rw [count_zero_of_hM s p 6 dmin (by omega) (by omega) hc9_0 hM]; simp [show dmin ≠ 1 by omega]
  have hcnt9 : s.count 9 = p.m9 := count_nine_of_hM s p 6 dmin (by omega) (by omega) hc9_0 hM (by omega)
  have hdmin_ge4 : 4 ≤ dmin := by
    by_contra hlt4
    have h23 : dmin = 2 ∨ dmin = 3 := by omega
    rcases h23 with rfl | rfl
    · have m1 := hM 1 (by omega); simp [DiffCount.cAt, hc1_0, hc8_0] at m1
      rw [L_two] at hL2_0; omega
    · have m2 := hM 2 (by omega); simp [DiffCount.cAt, hc7_0] at m2
      rw [L_two] at hL2_0; omega
  have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
  have hc3_0 : p.c3 = 0 := hbelow 3 (by omega) (by omega)
  have hdmin4 : dmin = 4 := by
    by_contra hne4
    have h56 : dmin = 5 ∨ dmin = 6 := by omega
    have hcnt3_lt : s.count 3 = p.c6 - 1 := by
      rcases h56 with rfl | rfl <;> (have := hM 3 (by omega); simp [DiffCount.cAt, hc3_0] at this; omega)
    have hL3 : L s 3 = p.c6 - 1 := by rw [L_three]; rw [L_two] at hL2_0; omega
    have hq := qU (v := 6) (a := 4) (b := 9) (i := p.c6 - 1) (by omega) (by omega) (by unfold DiffCount.r; omega)
      (Or.inr (by rw [hL3])) (Or.inl rfl) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc7_0] at hq; omega
  subst hdmin4
  have hc4 : 1 ≤ p.c4 := by simpa [DiffCount.cAt] using hcmin
  have hcnt3 : s.count 3 = p.c6 := by
    have := hM 3 (by omega); simp [DiffCount.cAt, hc3_0] at this; exact this
  have hcnt5 : s.count 5 = p.c5 + p.c4 := by
    have := count_at_eq s p 6 4 5 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt6 : s.count 6 = p.c6 := by
    have := count_at_eq s p 6 4 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc3_0] using this
  have hcnt7 : s.count 7 = 0 := by
    have := count_at_eq s p 6 4 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc7_0, hc2_0] using this
  have hcnt8 : s.count 8 = 0 := by
    have := count_at_eq s p 6 4 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc8_0, hc1_0] using this
  have hL3 : L s 3 = p.c6 := by rw [L_three]; rw [L_two] at hL2_0; omega
  have hL4 : L s 4 = p.r := hL4_fn (by omega)
  have hR7 : R s 7 = p.m9 := by rw [R_seven, hcnt7, hcnt8, hcnt9]; omega
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hm9_lt_r : p.m9 < p.r := by
    by_contra hge
    have hm2 : 2 ≤ p.m9 := by omega
    have hm_eq := hmid0 hm2
    have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
    have hr6 : 6 ≤ s[n - 1 - p.r]! := by
      rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 p.r hpr_lt, ← R_eq_countP s hs_lt,
        R_six, hcnt6, hcnt7, hcnt8, hcnt9]
      omega
    have hs_r5 : s[p.r]! ≤ 5 := by
      rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 p.r hpr_lt, ← L_eq_countP, L_five, hL4, hcnt5]
      omega
    omega
  have hc6_le_m9 : p.c6 ≤ p.m9 := by
    by_contra hgt
    have hq := qU (v := 6) (a := 3) (b := 6) (i := p.m9) (by omega) (by omega) hm9_lt_r
      (Or.inr (by rw [hL2_0]; omega)) (Or.inr (by rw [hR7])) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc7_0] at hq; omega
  have hq := qU (v := 4) (a := 4) (b := 6) (i := p.m9) (by omega) (by omega) hm9_lt_r
    (Or.inr (by rw [hL3]; exact hc6_le_m9)) (Or.inr (by rw [hR7])) (by omega)
  simp [DiffCount.C, hr_def, hc1_0, hc2_0, hc3_0] at hq; omega

private theorem b2_dmax7_absurd (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmin : ℕ) (hmin2 : 2 ≤ dmin) (hmin7 : dmin ≤ 7) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (habove : ∀ v, 7 < v → p.cAt v = 0)
    (hc7 : 1 ≤ p.c7) (hm9_pos : 1 ≤ p.m9) (hL1_0 : L s 1 = 0)
    (hL4_fn : dmin ≠ 5 → L s 4 = p.r)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 7 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 7 = 10 then 1 else 0)) :
    False := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hc8_0 : p.c8 = 0 := habove 8 (by omega)
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hcnt0 : s.count 0 = 0 := by rw [count_zero_of_hM s p 7 dmin (by omega) (by omega) hc9_0 hM]; simp [show dmin ≠ 1 by omega]
  have hcnt9 : s.count 9 = p.m9 := count_nine_of_hM s p 7 dmin (by omega) (by omega) hc9_0 hM (by omega)
  have hdmin_ge3 : 3 ≤ dmin := by
    by_contra hlt3
    have hd2 : dmin = 2 := by omega
    subst hd2
    have m1 := hM 1 (by omega); simp [DiffCount.cAt, hc1_0, hc8_0] at m1
    rw [L_one] at hL1_0; omega
  have hc2_0 : p.c2 = 0 := hbelow 2 (by omega) (by omega)
  have hdmin3 : dmin = 3 := by
    by_contra hne3
    have hge4 : 4 ≤ dmin := by omega
    have m2 := hM 2 (by omega)
    have hcnt2 : s.count 2 = p.c7 - 1 := by
      interval_cases dmin <;> (simp [DiffCount.cAt, hc2_0] at m2; omega)
    have hL2 : L s 2 = p.c7 - 1 := by rw [L_two]; rw [L_one] at hL1_0; omega
    have hq := qU (v := 7) (a := 3) (b := 9) (i := p.c7 - 1) (by omega) (by omega) (by unfold DiffCount.r; omega)
      (Or.inr (by rw [hL2])) (Or.inl rfl) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq; omega
  subst hdmin3
  have hc3 : 1 ≤ p.c3 := by simpa [DiffCount.cAt] using hcmin
  have hcnt2 : s.count 2 = p.c7 := by have := hM 2 (by omega); simp [DiffCount.cAt, hc2_0] at this; exact this
  have hcnt5 : s.count 5 = p.c5 + p.c4 := by
    have := count_at_eq s p 7 3 5 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt6 : s.count 6 = p.c6 + p.c3 := by
    have := count_at_eq s p 7 3 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt7 : s.count 7 = p.c7 := by
    have := count_at_eq s p 7 3 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc2_0] using this
  have hcnt8 : s.count 8 = 0 := by
    have := count_at_eq s p 7 3 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc8_0, hc1_0] using this
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hL2 : L s 2 = p.c7 := by rw [L_two]; rw [L_one] at hL1_0; omega
  have hL4 : L s 4 = p.r := hL4_fn (by omega)
  have hL3 : L s 3 = p.r - (p.c4 + p.c5) := by
    have hcnt3 : s.count 3 = p.c3 + p.c6 := by
      have := hM 3 (by omega)
      simp [DiffCount.cAt] at this
      omega
    rw [L_three]; rw [L_two, hL2] at *; rw [hcnt3, hr_def]; omega
  have hR8 : R s 8 = p.m9 := by rw [R_eight, hcnt8, hcnt9]; omega
  have hR7 : R s 7 = p.m9 + p.c7 := by rw [R_seven, hcnt7, hcnt8, hcnt9]; omega
  have hR6 : R s 6 = p.m9 + p.r - (p.c4 + p.c5) := by rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9, hr_def]; omega
  have hm9_lt_r : p.m9 < p.r := by
    by_contra hge
    have hm2 : 2 ≤ p.m9 := by omega
    have hm_eq := hmid0 hm2
    have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
    have hr7 : 7 ≤ s[n - 1 - p.r]! := by
      rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 7 p.r hpr_lt, ← R_eq_countP s hs_lt, hR7]
      omega
    have hs_r6 : s[p.r]! ≤ 6 := by
      rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 6 p.r hpr_lt, ← L_eq_countP, L_six, hL4, hcnt5, hcnt6, hr_def]
      omega
    omega
  have hc7_le_m9 : p.c7 ≤ p.m9 := by
    have hq := qU (v := 7) (a := 2) (b := 7) (i := p.m9) (by omega) (by omega) hm9_lt_r
      (Or.inr (by rw [hL1_0]; omega)) (Or.inr (by rw [hR8])) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq; exact hq
  have hC5_le_m9 : p.c7 + p.c6 + p.c5 ≤ p.m9 := by
    have hq := qU (v := 5) (a := 3) (b := 7) (i := p.m9) (by omega) (by omega) hm9_lt_r
      (Or.inr (by rw [hL2]; exact hc7_le_m9)) (Or.inr (by rw [hR8])) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq; exact hq
  have hm9c7_lt_r : p.m9 + p.c7 < p.r := by
    by_contra hge
    by_cases hm1 : p.m9 = 1
    · have hc7_eq1 : p.c7 = 1 := by omega
      have hc6_0 : p.c6 = 0 := by omega
      have hc5_0 : p.c5 = 0 := by omega
      have hc4_0 : p.c4 = 0 := by omega
      have hq := qL (v := 4) (a := 3) (b := 7) (i := 1) (by omega) (by omega) (by omega)
        (by rw [hL3]; omega) (by rw [hR7]; omega) (by omega)
      simp [DiffCount.C, hc9_0, hc8_0, hc7_eq1, hc6_0, hc5_0, hc4_0] at hq
    · have hm2 : 2 ≤ p.m9 := by omega
      have hm_eq := hmid0 hm2
      have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
      by_cases hlt : p.r < p.m9 + p.c7
      · have hr7 : 7 ≤ s[n - 1 - p.r]! := by
          rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 7 p.r hpr_lt, ← R_eq_countP s hs_lt, hR7]
          exact hlt
        have hs_r6 : s[p.r]! ≤ 6 := by
          rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 6 p.r hpr_lt, ← L_eq_countP, L_six, hL4, hcnt5, hcnt6, hr_def]
          omega
        omega
      · have heq : p.r = p.m9 + p.c7 := by omega
        by_cases hc45 : p.c4 + p.c5 = 0
        · have hq := qL (v := 4) (a := 3) (b := 7) (i := p.r - 1) (by omega) (by omega) (by omega)
            (by rw [hL3, hc45]; omega) (by rw [hR7]; omega) (by omega)
          simp [DiffCount.C, hc9_0, hc8_0] at hq; omega
        · have hr6 : 6 ≤ s[n - 1 - p.r]! := by
            rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 p.r hpr_lt, ← R_eq_countP s hs_lt, hR6]
            omega
          have hs_r5 : s[p.r]! ≤ 5 := by
            rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 p.r hpr_lt, ← L_eq_countP, L_five, hL4, hcnt5]
            omega
          omega
  have hC4_le : p.c6 + p.c5 + p.c4 ≤ p.m9 := by
    have hq := qU (v := 4) (a := 3) (b := 6) (i := p.m9 + p.c7) (by omega) (by omega) hm9c7_lt_r
      (Or.inr (by rw [hL2]; omega)) (Or.inr (by rw [hR7])) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0] at hq; omega
  by_cases hc45 : p.c4 + p.c5 = 0
  · have hmid6 : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 6 := by
      intro j hj1 hj2
      have hlen_s : s.length = 2 * p.r + p.m9 := by rw [hs_len, ← hp_len]; rfl
      have hjs : j < s.length := by omega
      have hge6 : 6 ≤ s[j]! := by
        by_contra hlt6
        have h5 : s[j]! ≤ 5 := by omega
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 j hjs, ← L_eq_countP, L_five, hL4, hcnt5] at h5
        omega
      have hle6 : s[j]! ≤ 6 := by
        by_contra hgt6
        have h7 : 7 ≤ s[j]! := by omega
        have hij : s.length - 1 - j < s.length := by omega
        have hidx : s.length - 1 - (s.length - 1 - j) = j := by omega
        have hrev := (DiffCount.pairwise_le_rev_ge_iff s hs_sort 7 (s.length - 1 - j) hij).mp
          (by rw [hidx]; exact h7)
        rw [← R_eq_countP s hs_lt, hR7] at hrev
        omega
      omega
    have hsid := universal_sum_identity s hs_sort hs_lt p n hs_len hp_len hdiff hL4 6 hmid6 7 3
      (by omega) (by omega) (by omega) (by omega) hM
    simp [hc1_0, hc2_0, hc8_0] at hsid
    omega
  · have hc45_le_m9 : p.c4 + p.c5 ≤ p.m9 := by
      by_contra hgt
      have hq := qU (v := 3) (a := 4) (b := 5) (i := p.r - 1) (by omega) (by omega) (by omega)
        (Or.inr (by rw [hL3]; omega)) (Or.inr (by rw [hR6]; omega)) (by omega)
      simp [DiffCount.C, hr_def, hc1_0, hc2_0] at hq; omega
    have hm9_eq_c45 : p.m9 = p.c4 + p.c5 := by
      by_contra hne
      have hm2 : 2 ≤ p.m9 := by omega
      have hm_eq := hmid0 hm2
      have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
      have hr6 : 6 ≤ s[n - 1 - p.r]! := by
        rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 p.r hpr_lt, ← R_eq_countP s hs_lt, hR6]
        omega
      have hs_r5 : s[p.r]! ≤ 5 := by
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 p.r hpr_lt, ← L_eq_countP, L_five, hL4, hcnt5]
        omega
      omega
    have hmid5 : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 5 := by
      intro j hj1 hj2
      have hlen_s : s.length = 2 * p.r + p.m9 := by rw [hs_len, ← hp_len]; rfl
      have hjs : j < s.length := by omega
      have hge5 : 5 ≤ s[j]! := by
        by_contra hlt5
        have h4 : s[j]! ≤ 4 := by omega
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 4 j hjs, ← L_eq_countP, hL4] at h4
        omega
      have hle5 : s[j]! ≤ 5 := by
        by_contra hgt5
        have h6 : 6 ≤ s[j]! := by omega
        have hij : s.length - 1 - j < s.length := by omega
        have hidx : s.length - 1 - (s.length - 1 - j) = j := by omega
        have hrev := (DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 (s.length - 1 - j) hij).mp
          (by rw [hidx]; exact h6)
        rw [← R_eq_countP s hs_lt, hR6] at hrev
        omega
      omega
    have hsid := universal_sum_identity s hs_sort hs_lt p n hs_len hp_len hdiff hL4 5 hmid5 7 3
      (by omega) (by omega) (by omega) (by omega) hM
    simp [hc1_0, hc2_0, hc8_0] at hsid
    have hc6_0 : p.c6 = 0 := by omega
    have hc4_2c7 : p.c4 = 2 * p.c7 := by omega
    have hq := qL (v := 6) (a := 3) (b := 9) (i := p.c7) (by omega) (by omega) (by omega)
      (by rw [hL3]; omega) (by rw [R_nine, hcnt9]; omega) (by omega)
    simp [DiffCount.C, hc9_0, hc8_0, hc6_0] at hq
    try omega

private theorem mid_eq_of_L_bounds (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (a : ℕ) (hLa : L s a = p.r) (hLa1 : p.r < L s (a + 1)) :
    ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = a + 1 := by
  intro j hj1 hj2
  have hlen_s : s.length = 2 * p.r + p.m9 := by rw [hs_len, ← hp_len]; rfl
  have hjs : j < s.length := by omega
  have hpr_lt : p.r < s.length := by omega
  have hge : a + 1 ≤ s[j]! := by
    by_contra hlt
    have hle : s[j]! ≤ a := by omega
    rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort a j hjs, ← L_eq_countP, hLa] at hle
    omega
  have hs_r_le : s[p.r]! ≤ a + 1 := by
    rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort (a + 1) p.r hpr_lt, ← L_eq_countP]
    exact hLa1
  have hle : s[j]! ≤ a + 1 := by
    by_cases hm1 : p.m9 = 1
    · have hjp : j = p.r := by omega
      rw [hjp]; exact hs_r_le
    · have hm2 : 2 ≤ p.m9 := by omega
      have hmid_eq := hmid0 hm2
      have hnr : n - 1 - p.r < s.length := by omega
      have hj_le : j ≤ n - 1 - p.r := by omega
      rcases eq_or_lt_of_le hj_le with heq | hlt_r
      · rw [heq, hmid_eq]; exact hs_r_le
      · have hle_r := (List.pairwise_iff_getElem.mp hs_sort) j (n - 1 - p.r) hjs hnr hlt_r
        rw [← getElem!_pos s j hjs, ← getElem!_pos s (n - 1 - p.r) hnr, hmid_eq] at hle_r
        omega
  omega

private theorem b2_dmax8_c45_zero_absurd (c2 c4 c5 c6 c7 c8 m9 : ℕ)
    (hc8 : 1 ≤ c8) (hc45 : c4 + c5 = 0) (hm9 : m9 = c8 + c7) (hc6_le : c6 ≤ c2)
    (hsid : ((9 : ℤ) - ↑(6 : ℕ)) * m9 + 6 * ↑(0 : ℕ) + 3 * c2 - 3 * c4 - 4 * c5 - 3 * c6 -
        2 * c7 - c8 + 1 + -1 = 0) : False := by
  omega

private theorem b2_dmax8_c8_le_c2_arith (c2 c4 c5 c6 c7 c8 m9 : ℕ)
    (hgt : ¬(c8 ≤ c2)) (hc6 : c6 = min c2 c8) (hm9 : m9 = c8 + c7) (hc45 : m9 = c4 + c5)
    (hsid : ((9 : ℤ) - ↑(5 : ℕ)) * m9 + 6 * ↑(0 : ℕ) + 3 * c2 - 3 * c4 - 4 * c5 - 3 * c6 -
        2 * c7 - c8 + 1 + -1 = 0) :
    c6 = c2 ∧ c7 = 0 ∧ c5 = 0 ∧ m9 = c8 := by
  omega

private theorem b2_dmax8_final_arith (c2 c4 c5 c6 c7 c8 m9 : ℕ)
    (hc6 : c6 = min c2 c8) (hc82 : c8 ≤ c2) (hm9 : m9 = c8 + c7) (hc45 : m9 = c4 + c5)
    (hc2 : c2 = c8 + c5)
    (hsid : ((9 : ℤ) - ↑(5 : ℕ)) * m9 + 6 * ↑(0 : ℕ) + 3 * c2 - 3 * c4 - 4 * c5 - 3 * c6 -
        2 * c7 - c8 + 1 + -1 = 0) :
    c6 = c8 ∧ c4 = c8 + c5 ∧ c7 = 2 * c5 ∧ m9 = c8 + 2 * c5 := by
  omega

private theorem b2_dmax8_c8_le_c2 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hc2 : 1 ≤ p.c2) (hc9_0 : p.c9 = 0) (hL2_m9 : L s 2 = p.m9 + p.c2) (hL3 : L s 3 = p.r - (p.c4 + p.c5))
    (hR8 : R s 8 = p.m9 + p.c8) (hm9_eq_c87 : p.m9 = p.c8 + p.c7)
    (hc6_eq_min : p.c6 = min p.c2 p.c8) (hm9_eq_c45 : p.m9 = p.c4 + p.c5)
    (hsid : ((9 : ℤ) - ↑(5 : ℕ)) * p.m9 + 6 * ↑(0 : ℕ) + 3 * p.c2 - 3 * p.c4 - 4 * p.c5 -
        3 * p.c6 - 2 * p.c7 - p.c8 + 1 + -1 = 0) :
    p.c8 ≤ p.c2 := by
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  by_contra hgt
  obtain ⟨hc6_eq, hc7_0, hc5_0, hm9_eq_c8⟩ := b2_dmax8_c8_le_c2_arith
    p.c2 p.c4 p.c5 p.c6 p.c7 p.c8 p.m9 hgt hc6_eq_min hm9_eq_c87 hm9_eq_c45 hsid
  have hc4_eq_c8 : p.c4 = p.c8 := by rw [← hm9_eq_c8, hm9_eq_c45, hc5_0, add_zero]
  have hi : L s 2 < p.r := by rw [hL2_m9, hm9_eq_c8, hr_def]; omega
  have h2 : L s 2 < R s 8 := by rw [hL2_m9, hR8]; exact Nat.add_lt_add_left (Nat.lt_of_not_le hgt) p.m9
  have h1 : L s 2 < L s 3 := by
    rw [hL2_m9, hL3, hm9_eq_c8, hr_def, hc9_0, hc7_0, hc6_eq, hc5_0, hc4_eq_c8]
    omega
  have hq := qL (v := 5) (a := 3) (b := 8) (i := L s 2) (by omega) (by omega) hi h1 h2 (by omega)
  simp only [DiffCount.C, hc9_0, hc7_0, hc6_eq, hc5_0] at hq
  rw [hL2_m9, hm9_eq_c8] at hq
  omega

private theorem b2_dmax8_part2_pos (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hc1_0 : p.c1 = 0) (hc8 : 1 ≤ p.c8) (hc9_0 : p.c9 = 0) (hc5 : 1 ≤ p.c5)
    (hL3 : L s 3 = p.r - (p.c4 + p.c5))
    (hR7 : R s 7 = p.m9 + p.c8 + p.c7 + p.c2) (hR8 : R s 8 = p.m9 + p.c8)
    (hm9_eq_c45 : p.m9 = p.c4 + p.c5)
    (hc6_eq : p.c6 = p.c8) (hc2_eq : p.c2 = p.c8 + p.c5) (hc4_eq : p.c4 = p.c8 + p.c5)
    (hc7_eq : p.c7 = 2 * p.c5) (hm9_eq : p.m9 = p.c8 + 2 * p.c5) :
    InClass p := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hr_val : p.r = 4 * p.c8 + 5 * p.c5 + p.c3 := by
    unfold DiffCount.r; rw [hc1_0, hc9_0, hc6_eq, hc2_eq, hc4_eq, hc7_eq]; omega
  have hL3_val : L s 3 = 3 * p.c8 + 3 * p.c5 + p.c3 := by
    rw [hL3, hr_val, hc4_eq]; omega
  have hR7_val : R s 7 = 3 * p.c8 + 5 * p.c5 := by
    rw [hR7, hm9_eq, hc7_eq, hc2_eq]; omega
  have hR8_val : R s 8 = 2 * p.c8 + 2 * p.c5 := by
    rw [hR8, hm9_eq]; omega
  have hC4_val : p.C 4 = 3 * p.c8 + 4 * p.c5 := by
    simp only [DiffCount.C, hc9_0, hc6_eq, hc4_eq, hc7_eq]; omega
  have hL3_lt : L s 3 < p.r := by rw [hL3_val, hr_val]; omega
  have hc5_le_c3 : p.c5 ≤ p.c3 := by
    have hR8_le : R s 8 ≤ L s 3 := by rw [hR8_val, hL3_val]; omega
    have hq := qU (v := 4) (a := 4) (b := 7) (i := L s 3) (by omega) (by omega) hL3_lt
      (Or.inr le_rfl) (Or.inr hR8_le) (by omega)
    simp only [DiffCount.C, hc9_0, hc6_eq, hc4_eq, hc7_eq] at hq
    rw [hL3_val] at hq; omega
  have hc3_le_c5 : p.c3 ≤ p.c5 := by
    by_contra hgt
    have hi : p.C 4 < p.r := by rw [hC4_val, hr_val]; omega
    have h1 : p.C 4 < L s 3 := by rw [hC4_val, hL3_val]; omega
    have h2 : p.C 4 < R s 7 := by rw [hC4_val, hR7_val]; omega
    have hq := qL (v := 4) (a := 3) (b := 7) (i := p.C 4) (by omega) (by omega) hi h1 h2 (by omega)
    simp only [DiffCount.C] at hq
    omega
  have hc3_eq : p.c3 = p.c5 := by omega
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p.c8, hc8, p.c5, hc5, ?_⟩)))
  cases p
  dsimp only at hc1_0 hc2_eq hc3_eq hc4_eq hc6_eq hc7_eq hc9_0 hm9_eq
  simp only [hc1_0, hc2_eq, hc3_eq, hc4_eq, hc6_eq, hc7_eq, hc9_0, hm9_eq]

private theorem b2_dmax8_part2 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hc1_0 : p.c1 = 0) (hc2 : 1 ≤ p.c2) (hc8 : 1 ≤ p.c8) (hc9_0 : p.c9 = 0)
    (hL2_m9 : L s 2 = p.m9 + p.c2) (hL3 : L s 3 = p.r - (p.c4 + p.c5))
    (hR7 : R s 7 = p.m9 + p.c8 + p.c7 + p.c2) (hR8 : R s 8 = p.m9 + p.c8) (hR9 : R s 9 = p.m9)
    (hm9_eq_c87 : p.m9 = p.c8 + p.c7) (hc6_le_c2 : p.c6 ≤ p.c2)
    (hc6_eq_min : p.c6 = min p.c2 p.c8) (hm9_eq_c45 : p.m9 = p.c4 + p.c5)
    (hsid : ((9 : ℤ) - ↑(5 : ℕ)) * p.m9 + 6 * ↑(0 : ℕ) + 3 * p.c2 - 3 * p.c4 - 4 * p.c5 -
        3 * p.c6 - 2 * p.c7 - p.c8 + 1 + -1 = 0) :
    InClass p := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hc8_le_c2 : p.c8 ≤ p.c2 :=
    b2_dmax8_c8_le_c2 s hs_sort hs_lt p n hs_len hp_len hdiff hc2 hc9_0 hL2_m9 hL3 hR8
      hm9_eq_c87 hc6_eq_min hm9_eq_c45 hsid
  have hc6_eq : p.c6 = p.c8 := by omega
  have hL2_lt : L s 2 < p.r := by rw [hL2_m9, hm9_eq_c87, hr_def]; omega
  have hc85_le_c2 : p.c8 + p.c5 ≤ p.c2 := by
    have hq := qU (v := 5) (a := 3) (b := 7) (i := L s 2) (by omega) (by omega) hL2_lt
      (Or.inr le_rfl) (Or.inr (by rw [hR8, hL2_m9]; omega)) (by omega)
    simp only [DiffCount.C, hc9_0, hc6_eq] at hq
    rw [hL2_m9] at hq; omega
  have hc2_le_c85 : p.c2 ≤ p.c8 + p.c5 := by
    have hq := qL (v := 5) (a := 2) (b := 7) (i := L s 2 - 1) (by omega) (by omega) (by omega)
      (by rw [hL2_m9]; omega) (by rw [hR7, hL2_m9]; omega) (by omega)
    simp only [DiffCount.C, hc9_0, hc6_eq] at hq
    rw [hL2_m9] at hq; omega
  have hc2_eq : p.c2 = p.c8 + p.c5 := by omega
  obtain ⟨_, hc4_eq, hc7_eq, hm9_eq⟩ := b2_dmax8_final_arith
    p.c2 p.c4 p.c5 p.c6 p.c7 p.c8 p.m9 hc6_eq_min hc8_le_c2 hm9_eq_c87 hm9_eq_c45 hc2_eq hsid
  by_cases hc5_0 : p.c5 = 0
  · refine Or.inr (Or.inr (Or.inl ⟨p.c8, hc8, p.c3, ?_⟩))
    have hc2_8 : p.c2 = p.c8 := by rw [hc2_eq, hc5_0, add_zero]
    have hc4_8 : p.c4 = p.c8 := by rw [hc4_eq, hc5_0, add_zero]
    have hc7_0 : p.c7 = 0 := by rw [hc7_eq, hc5_0, mul_zero]
    have hm9_8 : p.m9 = p.c8 := by rw [hm9_eq, hc5_0, mul_zero, add_zero]
    cases p
    dsimp only at hc1_0 hc2_8 hc4_8 hc5_0 hc6_eq hc7_0 hc9_0 hm9_8
    simp only [hc1_0, hc2_8, hc4_8, hc5_0, hc6_eq, hc7_0, hc9_0, hm9_8]
  · exact b2_dmax8_part2_pos s hs_sort hs_lt p n hs_len hp_len hdiff hc1_0 hc8 hc9_0
      (Nat.one_le_iff_ne_zero.mpr hc5_0) hL3 hR7 hR8 hm9_eq_c45 hc6_eq hc2_eq hc4_eq hc7_eq hm9_eq

private theorem b2_dmax8 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmin : ℕ) (hmin2 : 2 ≤ dmin) (hmin8 : dmin ≤ 8) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (hc8 : 1 ≤ p.c8) (hc9_0 : p.c9 = 0)
    (hm9_pos : 1 ≤ p.m9) (hL4_fn : dmin ≠ 5 → L s 4 = p.r)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + 8 = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + 8 = 10 then 1 else 0)) :
    InClass p := by
  have qU := fun {v a b i : ℕ} => quantile_upper_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have qL := fun {v a b i : ℕ} => quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := v) (a := a) (b := b) (i := i)
  have hc1_0 : p.c1 = 0 := hbelow 1 (by omega) (by omega)
  have hcnt0 : s.count 0 = 0 := by rw [count_zero_of_hM s p 8 dmin (by omega) (by omega) hc9_0 hM]; simp [show dmin ≠ 1 by omega]
  have hcnt9 : s.count 9 = p.m9 := count_nine_of_hM s p 8 dmin (by omega) (by omega) hc9_0 hM (by omega)
  have hR9 : R s 9 = p.m9 := by rw [R_nine, hcnt9]
  have hdmin2 : dmin = 2 := by
    by_contra hne2
    have hcnt1 : s.count 1 = p.c8 - 1 := by
      have m1 := hM 1 (by omega)
      interval_cases dmin <;> (simp [DiffCount.cAt, hc1_0] at m1; omega)
    have hL1 : L s 1 = p.c8 - 1 := by rw [L_one, hcnt0, hcnt1]; omega
    have hq := qU (v := 8) (a := 2) (b := 9) (i := p.c8 - 1) (by omega) (by omega) (by unfold DiffCount.r; omega)
      (Or.inr (by rw [hL1])) (Or.inl rfl) (by omega)
    simp [DiffCount.C, hc9_0] at hq; omega
  subst hdmin2
  have hc2 : 1 ≤ p.c2 := by simpa [DiffCount.cAt] using hcmin
  have hcnt1 : s.count 1 = p.c8 := by have := hM 1 (by omega); simp [DiffCount.cAt, hc1_0] at this; exact this
  have hcnt2 : s.count 2 = p.c2 + p.c7 := by have := hM 2 (by omega); simp [DiffCount.cAt] at this; exact this
  have hcnt3 : s.count 3 = p.c3 + p.c6 := by have := hM 3 (by omega); simp [DiffCount.cAt] at this; exact this
  have hcnt4 : s.count 4 = p.c4 + p.c5 := by
    have := count_at_eq s p 8 2 4 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt5 : s.count 5 = p.c5 + p.c4 := by
    have := count_at_eq s p 8 2 5 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt6 : s.count 6 = p.c6 + p.c3 := by
    have := count_at_eq s p 8 2 6 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt7 : s.count 7 = p.c7 + p.c2 := by
    have := count_at_eq s p 8 2 7 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt] using this
  have hcnt8 : s.count 8 = p.c8 := by
    have := count_at_eq s p 8 2 8 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [DiffCount.cAt, hc1_0] using this
  have hr_def : p.r = p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1 := rfl
  have hL1 : L s 1 = p.c8 := by rw [L_one, hcnt0, hcnt1]; omega
  have hL2 : L s 2 = p.c8 + p.c7 + p.c2 := by rw [L_two, hcnt0, hcnt1, hcnt2]; omega
  have hL3 : L s 3 = p.r - (p.c4 + p.c5) := by rw [L_three]; rw [L_two, hL2] at *; rw [hcnt3, hr_def]; omega
  have hL4 : L s 4 = p.r := hL4_fn (by omega)
  have hR8 : R s 8 = p.m9 + p.c8 := by rw [R_eight, hcnt8, hcnt9]; omega
  have hR7 : R s 7 = p.m9 + p.c8 + p.c7 + p.c2 := by rw [R_seven, hcnt7, hcnt8, hcnt9]; omega
  have hR6 : R s 6 = p.m9 + p.r - (p.c4 + p.c5) := by rw [R_six, hcnt6, hcnt7, hcnt8, hcnt9, hr_def]; omega
  have hc8_le_m9 : p.c8 ≤ p.m9 := by
    by_contra hgt
    have hq := qU (v := 8) (a := 1) (b := 8) (i := p.m9) (by omega) (by omega) (by omega)
      (Or.inr (by rw [L_zero, hcnt0]; omega)) (Or.inr (by rw [hR9])) (by omega)
    simp [DiffCount.C, hc9_0] at hq; omega
  have hm9_lt_r : p.m9 < p.r := by
    by_contra hge
    have hm2 : 2 ≤ p.m9 := by omega
    have hm_eq := hmid0 hm2
    have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
    by_cases hlt : p.r < p.m9
    · have hr9 : 9 ≤ s[n - 1 - p.r]! := by
        rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 9 p.r hpr_lt, ← R_eq_countP s hs_lt, hR9]
        exact hlt
      have hs_r8 : s[p.r]! ≤ 8 := by
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 8 p.r hpr_lt, ← L_eq_countP, L_eight, hL4, hcnt5, hcnt6, hcnt7, hcnt8, hr_def]
        omega
      omega
    · have heq : p.r = p.m9 := by omega
      have hr8 : 8 ≤ s[n - 1 - p.r]! := by
        rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 8 p.r hpr_lt, ← R_eq_countP s hs_lt, hR8]
        omega
      have hs_r7 : s[p.r]! ≤ 7 := by
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 7 p.r hpr_lt, ← L_eq_countP, L_seven, hL4, hcnt5, hcnt6, hcnt7, hr_def]
        omega
      omega
  have hc87_le_m9 : p.c8 + p.c7 ≤ p.m9 := by
    have hq := qU (v := 7) (a := 2) (b := 8) (i := p.m9) (by omega) (by omega) hm9_lt_r
      (Or.inr (by rw [hL1]; exact hc8_le_m9)) (Or.inr (by rw [hR9])) (by omega)
    simp [DiffCount.C, hc9_0] at hq; exact hq
  have hm9_eq_c87 : p.m9 = p.c8 + p.c7 := by
    by_contra hne
    have hq := qL (v := 7) (a := 2) (b := 9) (i := p.c8 + p.c7) (by omega) (by omega)
      (by omega) (by rw [hL2]; omega) (by rw [R_nine, hcnt9]; omega) (by omega)
    simp [DiffCount.C, hc9_0] at hq
    try omega
  have hL2_m9 : L s 2 = p.m9 + p.c2 := by rw [hL2, hm9_eq_c87]
  have hc6_le_c2 : p.c6 ≤ p.c2 := by
    by_cases hlt : L s 2 < p.r
    · have hq := qU (v := 6) (a := 3) (b := 8) (i := L s 2) (by omega) (by omega) hlt
        (Or.inr le_rfl) (Or.inr (by rw [hR9, hL2_m9]; omega)) (by omega)
      simp [DiffCount.C, hc9_0] at hq; rw [hL2_m9, hm9_eq_c87] at hq; omega
    · rw [hL2_m9, hm9_eq_c87, hr_def] at hlt; omega
  have hc6_le_c8 : p.c6 ≤ p.c8 := by
    by_cases hlt : R s 8 < p.r
    · have hq := qU (v := 6) (a := 2) (b := 7) (i := R s 8) (by omega) (by omega) hlt
        (Or.inr (by rw [hL1, hR8]; omega)) (Or.inr le_rfl) (by omega)
      simp [DiffCount.C, hc9_0] at hq; rw [hR8, hm9_eq_c87] at hq; omega
    · rw [hR8, hm9_eq_c87, hr_def] at hlt; omega
  have hc6_eq_min : p.c6 = min p.c2 p.c8 := by
    by_contra hne
    have hi : p.m9 + p.c6 < p.r := by omega
    have h1 : p.m9 + p.c6 < L s 2 := by rw [hL2_m9]; omega
    have h2 : p.m9 + p.c6 < R s 8 := by rw [hR8]; omega
    have hq := qL (v := 6) (a := 2) (b := 8) (i := p.m9 + p.c6) (by omega) (by omega) hi h1 h2 (by omega)
    simp [DiffCount.C, hc9_0] at hq; omega
  have hc45_le : p.c4 + p.c5 ≤ p.m9 := by
    by_contra hgt
    have hi : p.r - 1 < p.r := by omega
    have ha : L s 3 ≤ p.r - 1 := by rw [hL3]; omega
    have hb : R s 6 ≤ p.r - 1 := by rw [hR6]; omega
    have hq := qU (v := 2) (a := 4) (b := 5) (i := p.r - 1) (by omega) (by omega) hi
      (Or.inr (by simpa using ha)) (Or.inr (by simpa using hb)) (by omega)
    simp [DiffCount.C, hr_def, hc1_0] at hq; omega
  have hm9_eq_c45 : p.m9 = p.c4 + p.c5 := by
    by_contra hne
    by_cases hc45_0 : p.c4 + p.c5 = 0
    · have hc6_pos : 1 ≤ p.c6 := by omega
      have hcnt5_0 : s.count 5 = 0 := by rw [hcnt5]; omega
      have hL5 : L s 5 = p.r := by rw [L_five, hL4, hcnt5_0]; omega
      have hL6 : L s 6 = p.r + p.c6 + p.c3 := by rw [L_six, hL4, hcnt5_0, hcnt6]; omega
      have hmid6 : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 6 :=
        mid_eq_of_L_bounds s hs_sort p n hs_len hp_len hmid0 5 hL5 (by rw [show 5 + 1 = 6 from rfl, hL6]; omega)
      have hsid := universal_sum_identity s hs_sort hs_lt p n hs_len hp_len hdiff hL4 6 hmid6 8 2
        (by omega) (by omega) (by omega) (by omega) hM
      simp only [hc1_0, show (2 : ℕ) ≤ 4 by omega, show ¬((8 : ℕ) ≤ 4) by omega,
        show (8 : ℕ) ≠ 5 by omega, ↓reduceIte] at hsid
      exact b2_dmax8_c45_zero_absurd p.c2 p.c4 p.c5 p.c6 p.c7 p.c8 p.m9
        hc8 hc45_0 hm9_eq_c87 hc6_le_c2 hsid
    · have hm2 : 2 ≤ p.m9 := by omega
      have hm_eq := hmid0 hm2
      have hpr_lt : p.r < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
      have hr6 : 6 ≤ s[n - 1 - p.r]! := by
        rw [← hs_len, DiffCount.pairwise_le_rev_ge_iff s hs_sort 6 p.r hpr_lt, ← R_eq_countP s hs_lt, hR6]
        omega
      have hs_r5 : s[p.r]! ≤ 5 := by
        rw [DiffCount.pairwise_le_getElem_le_iff s hs_sort 5 p.r hpr_lt, ← L_eq_countP, L_five, hL4, hcnt5]
        omega
      omega
  have hmid5 : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 5 :=
    mid_eq_of_L_bounds s hs_sort p n hs_len hp_len hmid0 4 hL4 (by rw [L_five, hL4, hcnt5]; omega)
  have hsid := universal_sum_identity s hs_sort hs_lt p n hs_len hp_len hdiff hL4 5 hmid5 8 2
    (by omega) (by omega) (by omega) (by omega) hM
  simp only [hc1_0, show (2 : ℕ) ≤ 4 by omega, show ¬((8 : ℕ) ≤ 4) by omega,
    show (8 : ℕ) ≠ 5 by omega, ↓reduceIte] at hsid
  exact b2_dmax8_part2 s hs_sort hs_lt p n hs_len hp_len hdiff hc1_0 hc2 hc8 hc9_0
    hL2_m9 hL3 hR7 hR8 hR9 hm9_eq_c87 hc6_le_c2 hc6_eq_min hm9_eq_c45 hsid

theorem completeness_case_b2 (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmax dmin : ℕ) (hmax2 : 2 ≤ dmax) (hmax8 : dmax ≤ 8) (hcmax : 1 ≤ p.cAt dmax)
    (habove : ∀ v, dmax < v → p.cAt v = 0)
    (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (hmindmax : dmin ≤ dmax)
    (hm9_pos : 1 ≤ p.m9)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0)) :
    InClass p := by
  have hc9_0 : p.c9 = 0 := habove 9 (by omega)
  have hcnt9 : s.count 9 = p.m9 := count_nine_of_hM s p dmax dmin hmin9 hmax2 hc9_0 hM (by omega)
  have hcnt0 : s.count 0 = if dmin = 1 then 1 else 0 :=
    count_zero_of_hM s p dmax dmin hmin1 hmax8 hc9_0 hM
  have hdmin_ne1 : dmin ≠ 1 := by
    intro h1; subst h1
    have h1a : 0 < L s 0 := by rw [L_zero, hcnt0]; simp
    have h2a : 0 < R s 9 := by rw [R_nine, hcnt9]; omega
    have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff (v := 9) (a := 0) (b := 9) (i := 0)
      (by omega) (by omega) hr h1a h2a (by omega)
    simp [DiffCount.C, hc9_0] at hq
  have hdmin2 : 2 ≤ dmin := by omega
  have hs0_len : 0 < s.length := by rw [hs_len, ← hp_len]; unfold DiffCount.len; omega
  have hsn_last : s[n - 1]! = 9 := by
    have hge9 : 9 ≤ s[n - 1]! := by
      have := (DiffCount.pairwise_le_rev_ge_iff s hs_sort 9 0 hs0_len).mpr (by
        rw [← R_eq_countP s hs_lt, R_nine, hcnt9]; exact hm9_pos)
      simpa [hs_len] using this
    have hmem : s[n - 1]! ∈ s := by
      rw [getElem!_pos s (n - 1) (by omega)]; exact List.getElem_mem _
    have := hs_lt _ hmem; omega
  have hd0 : p.posDiffs[0]! = dmax := p.d0_eq_dmax dmax (by omega) (by omega) hcmax habove
  have hs0_val : s[0]! = 9 - dmax := by
    have h := hdiff 0 hr
    rw [Nat.sub_zero, hsn_last, hd0] at h
    have hmem : s[0]! ∈ s := by rw [getElem!_pos s 0 hs0_len]; exact List.getElem_mem _
    have := hs_lt _ hmem
    omega
  have hL_below : ∀ a, a ≤ 8 - dmax → L s a = 0 := by
    intro a ha
    by_contra hpos
    have h0 : 0 < L s a := Nat.pos_of_ne_zero hpos
    rw [L_eq_countP, ← DiffCount.pairwise_le_getElem_le_iff s hs_sort a 0 hs0_len] at h0
    omega
  have hL4_fn : dmin ≠ 5 → dmax ≠ 5 → L s 4 = p.r := fun h1 h2 =>
    L4_eq_r_of_ne5 s p dmax dmin hmin1 (by omega) hmax2 hmax8 hc9_0 h1 h2 hM
  by_cases hdmax5 : dmax = 5
  · subst hdmax5
    exact b2_dmax5 s hs_sort hs_lt p n hs_len hp_len hr hdiff hmid0 dmin hdmin2 hmindmax hcmin
      hbelow habove (by simpa [DiffCount.cAt] using hcmax) hm9_pos (hL_below 3 (by omega)) hM
  · have hdmax_ge6 : 6 ≤ dmax := by
      by_contra hlt6
      have hle4 : dmax ≤ 4 := by omega
      have hL4_0 : L s 4 = 0 := hL_below 4 (by omega)
      have hL4_r : L s 4 = p.r := hL4_fn (by omega) hdmax5
      omega
    by_cases hdmax6 : dmax = 6
    · subst hdmax6
      exact absurd (b2_dmax6_absurd s hs_sort hs_lt p n hs_len hp_len hr hdiff hmid0 dmin hdmin2 hmindmax hcmin
        hbelow habove (by simpa [DiffCount.cAt] using hcmax) hm9_pos (hL_below 2 (by omega))
        (fun h => hL4_fn h hdmax5) hM) False.elim
    · by_cases hdmax7 : dmax = 7
      · subst hdmax7
        exact absurd (b2_dmax7_absurd s hs_sort hs_lt p n hs_len hp_len hr hdiff hmid0 dmin hdmin2 hmindmax hcmin
          hbelow habove (by simpa [DiffCount.cAt] using hcmax) hm9_pos (hL_below 1 (by omega))
          (fun h => hL4_fn h hdmax5) hM) False.elim
      · have hdmax8 : dmax = 8 := by omega
        subst hdmax8
        exact b2_dmax8 s hs_sort hs_lt p n hs_len hp_len hr hdiff hmid0 dmin hdmin2 hmindmax hcmin
          hbelow (by simpa [DiffCount.cAt] using hcmax) hc9_0 hm9_pos (fun h => hL4_fn h hdmax5) hM

theorem completeness_core (s : List ℕ) (hs_sort : List.Pairwise (· ≤ ·) s) (hs_lt : ∀ x ∈ s, x < 10)
    (p : DiffCount) (n : ℕ) (hs_len : s.length = n) (hp_len : p.len = n) (hr : 1 ≤ p.r)
    (hdiff : ∀ i < p.r, s[n - 1 - i]! - s[i]! = p.posDiffs[i]!)
    (hmid0 : 2 ≤ p.m9 → s[n - 1 - p.r]! = s[p.r]!)
    (dmax dmin : ℕ) (hmax1 : 1 ≤ dmax) (hmax9 : dmax ≤ 9) (hcmax : 1 ≤ p.cAt dmax)
    (habove : ∀ v, dmax < v → p.cAt v = 0)
    (hmin1 : 1 ≤ dmin) (hmin9 : dmin ≤ 9) (hcmin : 1 ≤ p.cAt dmin)
    (hbelow : ∀ v, 1 ≤ v → v < dmin → p.cAt v = 0) (hmindmax : dmin ≤ dmax)
    (hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p.cAt v + (if v ≤ 9 then p.cAt (9 - v) else 0) + (if v = 9 then p.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0)) :
    InClass p := by
  by_cases h9 : dmax = 9
  · subst h9
    have hc9 : 1 ≤ p.c9 := by simpa [DiffCount.cAt] using hcmax
    exact completeness_case_nine s hs_sort hs_lt p n hs_len hp_len hdiff hc9 dmin hmin1 hmin9 hcmin hM
  · have hmax8 : dmax ≤ 8 := by omega
    have hdmax_ne1 : dmax ≠ 1 := by
      intro h1; subst h1
      have hdmin1 : dmin = 1 := by omega
      subst hdmin1
      have hc9_0 : p.c9 = 0 := habove 9 (by omega)
      have m0 := count_zero_of_hM s p 1 1 (by omega) (by omega) hc9_0 hM
      have m9' := hM 9 (by omega); simp [DiffCount.cAt, hc9_0] at m9'
      -- Wait at dmax=1, 0+1=1=dmin, and if dmax=1 -> 9+1=10! So s.count 9 = m9 + 1!
      have h1a : 0 < L s 0 := by rw [L_zero, m0]; simp
      have h2a : 0 < R s 9 := by rw [R_nine]; omega
      have hq := quantile_lower_C s hs_sort hs_lt p n hs_len hp_len hdiff
        (v := 9) (a := 0) (b := 9) (i := 0) (by omega) (by omega) hr h1a h2a (by omega)
      simp [DiffCount.C, hc9_0] at hq
    have hmax2 : 2 ≤ dmax := by omega
    by_cases hm9 : p.m9 = 0
    · exact completeness_case_b1 s hs_sort hs_lt p n hs_len hp_len hr hdiff dmax dmin
        hmax2 hmax8 hcmax habove hmin1 hmin9 hcmin hbelow hmindmax hm9 hM
    · exact completeness_case_b2 s hs_sort hs_lt p n hs_len hp_len hr hdiff hmid0 dmax dmin
        hmax2 hmax8 hcmax habove hmin1 hmin9 hcmin hbelow hmindmax (Nat.one_le_iff_ne_zero.mpr hm9) hM

/-! ## Section 5: Bijection between fixed points and solSet T1..T5 -/

def pT1 (x : ℕ) : DiffCount := ⟨0, 0, 0, 0, x, 0, 0, 0, 0, x⟩
def pT2 (y : ℕ) : DiffCount := ⟨0, 1, y, 0, 0, 1, 0, 0, 0, 0⟩
def pT3 (x y : ℕ) : DiffCount := ⟨0, x, y, x, 0, x, 0, x, 0, x⟩
def pT4 (x y : ℕ) : DiffCount := ⟨0, x + y, y, x + y, y, x, 2 * y, x, 0, x + 2 * y⟩
def pT5 (u x y z : ℕ) : DiffCount := ⟨x, z, y, z, x, z, x, z, u, z⟩

def toNat (p : DiffCount) : ℕ := Nat.ofDigits 10 (diffDigits p.posDiffs p.m9)

def pOf (m : ℕ) : DiffCount :=
  let s := (Nat.digits 10 m).insertionSort (· ≤ ·)
  let l := (List.range (s.length / 2)).map (fun i => s[s.length - 1 - i]! - s[i]!)
  ⟨l.count 1, l.count 2, l.count 3, l.count 4, l.count 5,
    l.count 6, l.count 7, l.count 8, l.count 9,
    s.length - 2 * (l.count 9 + l.count 8 + l.count 7 + l.count 6 + l.count 5 +
      l.count 4 + l.count 3 + l.count 2 + l.count 1)⟩

private theorem pairwise_le_append {a b : List ℕ} (ha : List.Pairwise (· ≤ ·) a)
    (hb : List.Pairwise (· ≤ ·) b) (hab : ∀ x ∈ a, ∀ y ∈ b, x ≤ y) :
    List.Pairwise (· ≤ ·) (a ++ b) :=
  List.pairwise_append.mpr ⟨ha, hb, fun x hx y hy => hab x hx y hy⟩

theorem zipWith_replicate_sub (k a b : ℕ) :
    List.zipWith (fun x y => x - y) (List.replicate k a) (List.replicate k b) =
      List.replicate k (a - b) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem sound_and_inv_of_decomposition (p : DiffCount) (lo hi : List ℕ)
    (hd : p.posDiffs ≠ []) (h1 : p.posDiffs.length = 1 → ∀ x ∈ p.posDiffs, 2 ≤ x)
    (hlo_len : lo.length = p.r) (hhi_len : hi.length = p.r)
    (hs_sort : List.Pairwise (· ≤ ·) (lo ++ List.replicate p.m9 5 ++ hi))
    (hs_lt : ∀ x ∈ lo ++ List.replicate p.m9 5 ++ hi, x < 10)
    (hs_perm : (diffDigits p.posDiffs p.m9).Perm (lo ++ List.replicate p.m9 5 ++ hi))
    (hzip : List.zipWith (· - ·) hi.reverse lo = p.posDiffs) :
    toNat p < 10 ^ p.len ∧ numDigits (toNat p) = p.len ∧ kaprekar (toNat p) = toNat p ∧ pOf (toNat p) = p := by
  set s := lo ++ List.replicate p.m9 5 ++ hi
  set l := diffDigits p.posDiffs p.m9
  have hlt10 : ∀ x ∈ l, x < 10 := diffDigits_lt_ten p.posDiffs p.posDiffs_bounds p.m9
  have hlast : ∀ h : l ≠ [], l.getLast h ≠ 0 :=
    diffDigits_getLast_ne_zero p.posDiffs hd p.posDiffs_bounds h1 p.m9
  have hdig : Nat.digits 10 (toNat p) = l :=
    Nat.digits_ofDigits 10 (by omega) l hlt10 hlast
  have hlen_l : l.length = p.len := by
    rw [diffDigits_length p.posDiffs hd p.m9, p.posDiffs_length, DiffCount.len]
  have hto_lt : toNat p < 10 ^ p.len := by
    rw [← hlen_l]; exact Nat.ofDigits_lt_base_pow_length (by omega) hlt10
  have hne0 : toNat p ≠ 0 := by
    rw [← Nat.digits_ne_nil_iff_ne_zero (b := 10), hdig, ← List.length_pos_iff_ne_nil, hlen_l]
    unfold DiffCount.len
    have hpr : 1 ≤ p.posDiffs.length := List.length_pos_iff_ne_nil.mpr hd
    rw [p.posDiffs_length] at hpr; omega
  have hnd : numDigits (toNat p) = p.len := by
    simp [numDigits, hne0, hdig, hlen_l]
  have hs_ins : (Nat.digits 10 (toNat p)).insertionSort (· ≤ ·) = s := by
    have hperm : ((Nat.digits 10 (toNat p)).insertionSort (· ≤ ·)).Perm s := by
      rw [hdig]; exact (List.perm_insertionSort (· ≤ ·) l).trans hs_perm
    exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_insertionSort (· ≤ ·) _) hs_sort
  have hs_len : s.length = p.len := by rw [← hlen_l]; exact hs_perm.symm.length_eq
  have hdiff : ∀ i < p.r, s[p.len - 1 - i]! - s[i]! = p.posDiffs[i]! := by
    intro i hir
    have hi_lo : s[i]! = lo[i]! := by
      have h1a : i < (lo ++ List.replicate p.m9 5).length := by simp [hlo_len]; omega
      dsimp only [s]
      rw [list_getElem!_append_left h1a, list_getElem!_append_left (by omega)]
    have hi_hi : s[p.len - 1 - i]! = hi.reverse[i]! := by
      have hpre : (lo ++ List.replicate p.m9 5).length = p.r + p.m9 := by simp [hlo_len]
      have hge : (lo ++ List.replicate p.m9 5).length ≤ p.len - 1 - i := by
        unfold DiffCount.len; omega
      dsimp only [s]
      rw [list_getElem!_append_right hge, hpre]
      have hidx : p.len - 1 - i - (p.r + p.m9) = hi.length - 1 - i := by
        unfold DiffCount.len; omega
      rw [hidx, getElem!_pos hi _ (by omega), getElem!_pos hi.reverse _ (by rw [List.length_reverse]; omega),
        List.getElem_reverse]
    have hzi : (List.zipWith (· - ·) hi.reverse lo)[i]! = hi.reverse[i]! - lo[i]! := by
      have hlz : i < (List.zipWith (· - ·) hi.reverse lo).length := by
        rw [List.length_zipWith, List.length_reverse, hhi_len, hlo_len, min_self]; exact hir
      have h1r : i < hi.reverse.length := by rw [List.length_reverse, hhi_len]; exact hir
      have h2l : i < lo.length := by rw [hlo_len]; exact hir
      rw [getElem!_pos (List.zipWith (· - ·) hi.reverse lo) i hlz, List.getElem_zipWith,
        getElem!_pos hi.reverse i h1r, getElem!_pos lo i h2l]
    rw [hi_lo, hi_hi, ← hzi, hzip]
  have hmid : ∀ j, p.r ≤ j → j < p.r + p.m9 → s[j]! = 5 := by
    intro j hj1 hj2
    have ha1 : j < (lo ++ List.replicate p.m9 5).length := by simp [hlo_len]; omega
    dsimp only [s]
    rw [list_getElem!_append_left ha1, list_getElem!_append_right (by omega), hlo_len]
    have hjr : j - p.r < p.m9 := by omega
    rw [getElem!_pos (List.replicate p.m9 5) _ (by simpa using hjr), List.getElem_replicate]
  have hmid_pair : ∀ i, p.r ≤ i → i < p.len / 2 → s[p.len - 1 - i]! = s[i]! := by
    intro i hi1 hi2
    have hlen_def : p.len = 2 * p.r + p.m9 := rfl
    rw [hmid i hi1 (by omega), hmid (p.len - 1 - i) (by omega) (by omega)]
  have hkap_int : ((kaprekar (toNat p) : ℕ) : ℤ) = ((toNat p : ℕ) : ℤ) := by
    have hle := ofDigits_reverse_le s hs_sort
    have hkap_eq : kaprekar (toNat p) = Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse := by
      simp [kaprekar, hs_ins]
    rw [hkap_eq, Nat.cast_sub hle]
    rw [ofDigits_sub_reverse_eq_diff_sum s p.len hs_len]
    have hlen_half : p.len / 2 = p.r + (p.len / 2 - p.r) := by unfold DiffCount.len; omega
    rw [hlen_half, Finset.sum_range_add]
    have htail_0 : ∑ x ∈ Finset.range (p.len / 2 - p.r),
        ((s[p.len - 1 - (p.r + x)]! : ℤ) - (s[p.r + x]! : ℤ)) *
          (10 ^ (p.len - 1 - (p.r + x)) - 10 ^ (p.r + x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [hmid_pair (p.r + x) (by omega) (by omega)]; ring
    rw [htail_0, add_zero]
    rw [show toNat p = Nat.ofDigits 10 (diffDigits p.posDiffs p.m9) from rfl,
      ofDigits_diffDigits p.posDiffs hd p.posDiffs_bounds p.m9, p.posDiffs_length]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hle_i : s[i]! ≤ s[p.len - 1 - i]! := by
      have h1a : i < s.length := by rw [hs_len]; unfold DiffCount.len; omega
      have h2a : p.len - 1 - i < s.length := by rw [hs_len]; unfold DiffCount.len; omega
      rw [getElem!_pos s i h1a, getElem!_pos s (p.len - 1 - i) h2a]
      exact hs_sort.rel_get_of_lt (by simpa using (by unfold DiffCount.len; omega : i < p.len - 1 - i))
    have := hdiff i hi'
    have hlen_p : p.len = 2 * p.r + p.m9 := rfl
    rw [hlen_p] at hle_i
    rw [← this, hlen_p]
    push_cast [hle_i]
    rfl
  have hpof : pOf (toNat p) = p := by
    set ld := (List.range (s.length / 2)).map (fun i => s[s.length - 1 - i]! - s[i]!)
    have hld_eq : ld = p.posDiffs ++ List.replicate (s.length / 2 - p.r) 0 := by
      apply List.ext_getElem
      · simp [ld, p.posDiffs_length, hs_len, DiffCount.len]; omega
      · intro i h1a h2a
        simp only [ld, List.length_map, List.length_range] at h1a
        simp only [ld, List.getElem_map, List.getElem_range]
        by_cases hir : i < p.r
        · rw [List.getElem_append_left (by rw [p.posDiffs_length]; exact hir),
            hs_len, hdiff i hir, getElem!_pos p.posDiffs i (by rw [p.posDiffs_length]; exact hir)]
        · have hir' : p.posDiffs.length ≤ i := by rw [p.posDiffs_length]; omega
          rw [List.getElem_append_right hir', List.getElem_replicate, hs_len]
          rw [hmid_pair i (by omega) (by rw [← hs_len]; exact h1a), Nat.sub_self]
    have hcnt : ∀ v, 1 ≤ v → v ≤ 9 → ld.count v = p.cAt v := by
      intro v hv1 hv9
      rw [hld_eq, List.count_append, p.posDiffs_count]
      simp [List.count_replicate, show (0 : ℕ) ≠ v by omega]
    unfold pOf
    rw [hs_ins]
    change ⟨ld.count 1, ld.count 2, ld.count 3, ld.count 4, ld.count 5,
      ld.count 6, ld.count 7, ld.count 8, ld.count 9,
      s.length - 2 * (ld.count 9 + ld.count 8 + ld.count 7 + ld.count 6 + ld.count 5 +
        ld.count 4 + ld.count 3 + ld.count 2 + ld.count 1)⟩ = p
    have hc1 := hcnt 1 (by omega) (by omega)
    have hc2 := hcnt 2 (by omega) (by omega)
    have hc3 := hcnt 3 (by omega) (by omega)
    have hc4 := hcnt 4 (by omega) (by omega)
    have hc5 := hcnt 5 (by omega) (by omega)
    have hc6 := hcnt 6 (by omega) (by omega)
    have hc7 := hcnt 7 (by omega) (by omega)
    have hc8 := hcnt 8 (by omega) (by omega)
    have hc9 := hcnt 9 (by omega) (by omega)
    cases p
    simp only [DiffCount.cAt, DiffCount.len, DiffCount.r] at hs_len hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 ⊢
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hs_len]
    congr 1; omega
  exact ⟨hto_lt, hnd, by omega, hpof⟩

theorem sound_T1 (x : ℕ) (hx : 1 ≤ x) :
    toNat (pT1 x) < 10 ^ (pT1 x).len ∧ numDigits (toNat (pT1 x)) = (pT1 x).len ∧
      kaprekar (toNat (pT1 x)) = toNat (pT1 x) ∧ pOf (toNat (pT1 x)) = pT1 x := by
  have hr : (pT1 x).r = x := by simp [DiffCount.r, pT1]
  have hpos : (pT1 x).posDiffs = List.replicate x 5 := by simp [DiffCount.posDiffs, pT1]
  have hd : (pT1 x).posDiffs ≠ [] := by rw [hpos]; simp; omega
  have h1 : (pT1 x).posDiffs.length = 1 → ∀ a ∈ (pT1 x).posDiffs, 2 ≤ a := by
    intro _ a ha; rw [hpos, List.mem_replicate] at ha; omega
  have hsort : List.Pairwise (· ≤ ·) (List.replicate x 4 ++ List.replicate x 5 ++ List.replicate x 9) := by
    have hrep : ∀ (k a : ℕ), List.Pairwise (· ≤ ·) (List.replicate k a) := fun k a =>
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    refine pairwise_le_append (pairwise_le_append (hrep _ _) (hrep _ _) ?_) (hrep _ _) ?_
    · intro a ha b hb; rw [List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega
  have hlt : ∀ a ∈ List.replicate x 4 ++ List.replicate x 5 ++ List.replicate x 9, a < 10 := by
    intro a ha; simp only [List.mem_append, List.mem_replicate] at ha; omega
  have hperm : (diffDigits (pT1 x).posDiffs (pT1 x).m9).Perm
      (List.replicate x 4 ++ List.replicate x 5 ++ List.replicate x 9) := by
    rw [List.perm_iff_count]; intro v
    have hcnt := DiffCount.diffDigits_count (pT1 x) 5 5 (by omega) (by omega)
      (by simp [DiffCount.cAt, pT1]; omega)
      (fun u hu => by by_cases hu9 : u ≤ 9 <;> [interval_cases u <;> simp [DiffCount.cAt, pT1] at * <;> omega; exact DiffCount.cAt_eq_zero_of_gt_nine _ (by omega)])
      (by omega) (by omega) (by simp [DiffCount.cAt, pT1]; omega)
      (fun u hu1 hu2 => by interval_cases u <;> simp [DiffCount.cAt, pT1] <;> omega) v
    by_cases hv : v < 10
    · have hc := hcnt hv
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      interval_cases v <;> simp [DiffCount.cAt, pT1] at hc ⊢ <;> omega
    · rw [List.count_eq_zero.mpr (fun hm => by have := diffDigits_lt_ten _ (DiffCount.posDiffs_bounds _) _ _ hm; omega),
        List.count_eq_zero.mpr (fun hm => by have := hlt v hm; omega)]
  have hzip : List.zipWith (· - ·) (List.replicate x 9).reverse (List.replicate x 4) = (pT1 x).posDiffs := by
    rw [List.reverse_replicate, zipWith_replicate_sub, hpos]
  exact sound_and_inv_of_decomposition (pT1 x) (List.replicate x 4) (List.replicate x 9)
    hd h1 (by simp [hr]) (by simp [hr]) hsort hlt hperm hzip

theorem sound_T2 (y : ℕ) :
    toNat (pT2 y) < 10 ^ (pT2 y).len ∧ numDigits (toNat (pT2 y)) = (pT2 y).len ∧
      kaprekar (toNat (pT2 y)) = toNat (pT2 y) ∧ pOf (toNat (pT2 y)) = pT2 y := by
  have hr : (pT2 y).r = y + 2 := by simp [DiffCount.r, pT2]; omega
  have hpos : (pT2 y).posDiffs = [6] ++ List.replicate y 3 ++ [2] := by
    simp [DiffCount.posDiffs, pT2]
  have hd : (pT2 y).posDiffs ≠ [] := by rw [hpos]; simp
  have h1 : (pT2 y).posDiffs.length = 1 → ∀ a ∈ (pT2 y).posDiffs, 2 ≤ a := by
    intro hlen; rw [hpos] at hlen; simp at hlen
  set lo := [1] ++ List.replicate y 3 ++ [4]
  set hi := List.replicate (y + 1) 6 ++ [7]
  have hm9 : (pT2 y).m9 = 0 := rfl
  have hsort : List.Pairwise (· ≤ ·) (lo ++ List.replicate (pT2 y).m9 5 ++ hi) := by
    rw [hm9, List.replicate_zero, List.append_nil]
    have hrep : ∀ (k a : ℕ), List.Pairwise (· ≤ ·) (List.replicate k a) := fun k a =>
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    refine pairwise_le_append
      (pairwise_le_append (pairwise_le_append (List.pairwise_singleton _ _) (hrep _ _)
        (by intro a ha b hb; simp at ha hb; omega)) (List.pairwise_singleton _ _)
        (by intro a ha b hb; simp at ha hb; omega))
      (pairwise_le_append (hrep _ _) (List.pairwise_singleton _ _)
        (by intro a ha b hb; simp at ha hb; omega))
      (by intro a ha b hb; simp only [lo, hi, List.mem_append, List.mem_singleton, List.mem_replicate] at ha hb; omega)
  have hlt : ∀ a ∈ lo ++ List.replicate (pT2 y).m9 5 ++ hi, a < 10 := by
    intro a ha; simp only [lo, hi, hm9, List.replicate_zero, List.append_nil,
      List.mem_append, List.mem_singleton, List.mem_replicate] at ha
    rcases ha with (((rfl | ⟨_, rfl⟩) | rfl) | (⟨_, rfl⟩ | rfl)) <;> omega
  have hperm : (diffDigits (pT2 y).posDiffs (pT2 y).m9).Perm (lo ++ List.replicate (pT2 y).m9 5 ++ hi) := by
    rw [List.perm_iff_count]; intro v
    have hcnt := DiffCount.diffDigits_count (pT2 y) 6 2 (by omega) (by omega)
      (by simp [DiffCount.cAt, pT2])
      (fun u hu => by by_cases hu9 : u ≤ 9 <;> [interval_cases u <;> simp [DiffCount.cAt, pT2] at * <;> omega; exact DiffCount.cAt_eq_zero_of_gt_nine _ (by omega)])
      (by omega) (by omega) (by simp [DiffCount.cAt, pT2])
      (fun u hu1 hu2 => by interval_cases u <;> simp [DiffCount.cAt, pT2] <;> omega) v
    by_cases hv : v < 10
    · have hc := hcnt hv
      simp only [lo, hi, hm9, List.replicate_zero, List.append_nil, List.count_append,
        List.count_cons, List.count_nil, List.count_replicate, beq_iff_eq]
      interval_cases v <;> simp [DiffCount.cAt, pT2] at hc ⊢ <;> omega
    · rw [List.count_eq_zero.mpr (fun hm => by have := diffDigits_lt_ten _ (DiffCount.posDiffs_bounds _) _ _ hm; omega),
        List.count_eq_zero.mpr (fun hm => by have := hlt v hm; omega)]
  have hzip : List.zipWith (· - ·) hi.reverse lo = (pT2 y).posDiffs := by
    have hrev : hi.reverse = [7] ++ List.replicate y 6 ++ [6] := by
      simp [hi, List.reverse_append, List.replicate_succ]
    rw [hrev, hpos]; simp only [lo, List.append_assoc]
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp)]
    simp [zipWith_replicate_sub]
  exact sound_and_inv_of_decomposition (pT2 y) lo hi hd h1
    (by simp [lo, hr]) (by simp [hi, hr]) hsort hlt hperm hzip

theorem sound_T3 (x y : ℕ) (hx : 1 ≤ x) :
    toNat (pT3 x y) < 10 ^ (pT3 x y).len ∧ numDigits (toNat (pT3 x y)) = (pT3 x y).len ∧
      kaprekar (toNat (pT3 x y)) = toNat (pT3 x y) ∧ pOf (toNat (pT3 x y)) = pT3 x y := by
  have hr : (pT3 x y).r = 4 * x + y := by simp [DiffCount.r, pT3]; omega
  have hpos : (pT3 x y).posDiffs = List.replicate x 8 ++ List.replicate x 6 ++
      List.replicate x 4 ++ List.replicate y 3 ++ List.replicate x 2 := by
    simp [DiffCount.posDiffs, pT3, List.append_assoc]
  have hd : (pT3 x y).posDiffs ≠ [] := by
    rw [hpos]; intro h; have := congrArg List.length h; simp at this; omega
  have h1 : (pT3 x y).posDiffs.length = 1 → ∀ a ∈ (pT3 x y).posDiffs, 2 ≤ a := by
    intro hlen; rw [hpos] at hlen; simp at hlen; omega
  set lo := List.replicate x 1 ++ List.replicate x 2 ++ List.replicate (x + y) 3 ++ List.replicate x 4
  set hi := List.replicate (x + y) 6 ++ List.replicate x 7 ++ List.replicate x 8 ++ List.replicate x 9
  have hm9 : (pT3 x y).m9 = x := rfl
  have hrep : ∀ (k a : ℕ), List.Pairwise (· ≤ ·) (List.replicate k a) := fun k a =>
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hsort : List.Pairwise (· ≤ ·) (lo ++ List.replicate (pT3 x y).m9 5 ++ hi) := by
    have hlo : List.Pairwise (· ≤ ·) lo := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (hrep _ _) (hrep _ _)
        (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    have hhi : List.Pairwise (· ≤ ·) hi := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (hrep _ _) (hrep _ _)
        (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    refine pairwise_le_append (pairwise_le_append hlo (hrep _ _) ?_) hhi ?_
    · intro a ha b hb; simp only [lo, List.mem_append, List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp only [lo, hi, List.mem_append, List.mem_replicate] at ha hb; omega
  have hlt : ∀ a ∈ lo ++ List.replicate (pT3 x y).m9 5 ++ hi, a < 10 := by
    intro a ha; simp only [lo, hi, hm9, List.mem_append, List.mem_replicate] at ha; omega
  have hperm : (diffDigits (pT3 x y).posDiffs (pT3 x y).m9).Perm (lo ++ List.replicate (pT3 x y).m9 5 ++ hi) := by
    rw [List.perm_iff_count]; intro v
    have hcnt := DiffCount.diffDigits_count (pT3 x y) 8 2 (by omega) (by omega)
      (by simp [DiffCount.cAt, pT3]; omega)
      (fun u hu => by by_cases hu9 : u ≤ 9 <;> [interval_cases u <;> simp [DiffCount.cAt, pT3] at * <;> omega; exact DiffCount.cAt_eq_zero_of_gt_nine _ (by omega)])
      (by omega) (by omega) (by simp [DiffCount.cAt, pT3]; omega)
      (fun u hu1 hu2 => by interval_cases u <;> simp [DiffCount.cAt, pT3] <;> omega) v
    by_cases hv : v < 10
    · have hc := hcnt hv
      simp only [lo, hi, hm9, List.count_append, List.count_replicate, beq_iff_eq]
      interval_cases v <;> simp [DiffCount.cAt, pT3] at hc ⊢ <;> omega
    · rw [List.count_eq_zero.mpr (fun hm => by have := diffDigits_lt_ten _ (DiffCount.posDiffs_bounds _) _ _ hm; omega),
        List.count_eq_zero.mpr (fun hm => by have := hlt v hm; omega)]
  have hzip : List.zipWith (· - ·) hi.reverse lo = (pT3 x y).posDiffs := by
    have hlo_eq : lo = List.replicate x 1 ++ (List.replicate x 2 ++
        (List.replicate x 3 ++ (List.replicate y 3 ++ List.replicate x 4))) := by
      simp only [lo, List.replicate_add, List.append_assoc]
    have hhi_eq : hi.reverse = List.replicate x 9 ++ (List.replicate x 8 ++
        (List.replicate x 7 ++ (List.replicate y 6 ++ List.replicate x 6))) := by
      dsimp only [hi]
      rw [show x + y = y + x from Nat.add_comm x y]
      simp only [List.reverse_append, List.reverse_replicate]
      simp only [List.replicate_add, List.append_assoc]
    rw [hlo_eq, hhi_eq, hpos]; simp only [List.append_assoc]
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp)]
    simp [zipWith_replicate_sub]
  exact sound_and_inv_of_decomposition (pT3 x y) lo hi hd h1
    (by simp [lo, hr]; omega) (by simp [hi, hr]; omega) hsort hlt hperm hzip

theorem sound_T4 (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    toNat (pT4 x y) < 10 ^ (pT4 x y).len ∧ numDigits (toNat (pT4 x y)) = (pT4 x y).len ∧
      kaprekar (toNat (pT4 x y)) = toNat (pT4 x y) ∧ pOf (toNat (pT4 x y)) = pT4 x y := by
  have hr : (pT4 x y).r = 4 * x + 6 * y := by simp [DiffCount.r, pT4]; omega
  have hpos : (pT4 x y).posDiffs = List.replicate x 8 ++ List.replicate (2 * y) 7 ++
      List.replicate x 6 ++ List.replicate y 5 ++ List.replicate (x + y) 4 ++
      List.replicate y 3 ++ List.replicate (x + y) 2 := by
    simp [DiffCount.posDiffs, pT4, List.append_assoc]
  have hd : (pT4 x y).posDiffs ≠ [] := by
    rw [hpos]; intro h; have := congrArg List.length h; simp at this; omega
  have h1 : (pT4 x y).posDiffs.length = 1 → ∀ a ∈ (pT4 x y).posDiffs, 2 ≤ a := by
    intro hlen; rw [hpos] at hlen; simp at hlen; omega
  set lo := List.replicate x 1 ++ List.replicate (x + 3 * y) 2 ++ List.replicate (x + y) 3 ++
    List.replicate (x + 2 * y) 4
  set hi := List.replicate (x + y) 6 ++ List.replicate (x + 3 * y) 7 ++
    List.replicate x 8 ++ List.replicate (x + 2 * y) 9
  have hm9 : (pT4 x y).m9 = x + 2 * y := rfl
  have hrep : ∀ (k a : ℕ), List.Pairwise (· ≤ ·) (List.replicate k a) := fun k a =>
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hsort : List.Pairwise (· ≤ ·) (lo ++ List.replicate (pT4 x y).m9 5 ++ hi) := by
    have hlo : List.Pairwise (· ≤ ·) lo := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (hrep _ _) (hrep _ _)
        (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    have hhi : List.Pairwise (· ≤ ·) hi := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (hrep _ _) (hrep _ _)
        (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)) (hrep _ _)
        (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    refine pairwise_le_append (pairwise_le_append hlo (hrep _ _) ?_) hhi ?_
    · intro a ha b hb; simp only [lo, List.mem_append, List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp only [lo, hi, List.mem_append, List.mem_replicate] at ha hb; omega
  have hlt : ∀ a ∈ lo ++ List.replicate (pT4 x y).m9 5 ++ hi, a < 10 := by
    intro a ha; simp only [lo, hi, hm9, List.mem_append, List.mem_replicate] at ha; omega
  have hperm : (diffDigits (pT4 x y).posDiffs (pT4 x y).m9).Perm (lo ++ List.replicate (pT4 x y).m9 5 ++ hi) := by
    rw [List.perm_iff_count]; intro v
    have hcnt := DiffCount.diffDigits_count (pT4 x y) 8 2 (by omega) (by omega)
      (by simp [DiffCount.cAt, pT4]; omega)
      (fun u hu => by by_cases hu9 : u ≤ 9 <;> [interval_cases u <;> simp [DiffCount.cAt, pT4] at * <;> omega; exact DiffCount.cAt_eq_zero_of_gt_nine _ (by omega)])
      (by omega) (by omega) (by simp [DiffCount.cAt, pT4]; omega)
      (fun u hu1 hu2 => by interval_cases u <;> simp [DiffCount.cAt, pT4] <;> omega) v
    by_cases hv : v < 10
    · have hc := hcnt hv
      simp only [lo, hi, hm9, List.count_append, List.count_replicate, beq_iff_eq]
      interval_cases v <;> simp [DiffCount.cAt, pT4] at hc ⊢ <;> omega
    · rw [List.count_eq_zero.mpr (fun hm => by have := diffDigits_lt_ten _ (DiffCount.posDiffs_bounds _) _ _ hm; omega),
        List.count_eq_zero.mpr (fun hm => by have := hlt v hm; omega)]
  have hzip : List.zipWith (· - ·) hi.reverse lo = (pT4 x y).posDiffs := by
    have hlo_eq : lo = List.replicate x 1 ++ (List.replicate (2 * y) 2 ++ (List.replicate x 2 ++
        (List.replicate y 2 ++ (List.replicate (x + y) 3 ++ (List.replicate y 4 ++ List.replicate (x + y) 4))))) := by
      have ha : x + 3 * y = 2 * y + x + y := by omega
      have hb : x + 2 * y = y + (x + y) := by omega
      simp only [lo, ha, hb, List.replicate_add, List.append_assoc]
    have hhi_eq : hi.reverse = List.replicate x 9 ++ (List.replicate (2 * y) 9 ++ (List.replicate x 8 ++
        (List.replicate y 7 ++ (List.replicate (x + y) 7 ++ (List.replicate y 7 ++ List.replicate (x + y) 6))))) := by
      have hb : x + 3 * y = y + (x + y) + y := by omega
      simp only [hi, List.reverse_append, List.reverse_replicate]
      rw [hb]; simp only [List.replicate_add, List.append_assoc]
    rw [hlo_eq, hhi_eq, hpos]; simp only [List.append_assoc]
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp)]
    simp [zipWith_replicate_sub]
  exact sound_and_inv_of_decomposition (pT4 x y) lo hi hd h1
    (by simp [lo, hr]; omega) (by simp [hi, hr]; omega) hsort hlt hperm hzip

theorem sound_T5 (u x y z : ℕ) (hu : 1 ≤ u) (hx : 1 ≤ x) :
    toNat (pT5 u x y z) < 10 ^ (pT5 u x y z).len ∧ numDigits (toNat (pT5 u x y z)) = (pT5 u x y z).len ∧
      kaprekar (toNat (pT5 u x y z)) = toNat (pT5 u x y z) ∧ pOf (toNat (pT5 u x y z)) = pT5 u x y z := by
  have hr : (pT5 u x y z).r = u + 3 * x + y + 4 * z := by simp [DiffCount.r, pT5]; omega
  have hpos : (pT5 u x y z).posDiffs = List.replicate u 9 ++ List.replicate z 8 ++
      List.replicate x 7 ++ List.replicate z 6 ++ List.replicate x 5 ++ List.replicate z 4 ++
      List.replicate y 3 ++ List.replicate z 2 ++ List.replicate x 1 := by
    simp [DiffCount.posDiffs, pT5, List.append_assoc]
  have hd : (pT5 u x y z).posDiffs ≠ [] := by
    rw [hpos]; intro h; have := congrArg List.length h; simp at this; omega
  have h1 : (pT5 u x y z).posDiffs.length = 1 → ∀ a ∈ (pT5 u x y z).posDiffs, 2 ≤ a := by
    intro hlen; rw [hpos] at hlen; simp at hlen; omega
  set lo := List.replicate u 0 ++ List.replicate (x + z) 1 ++ List.replicate (x + z) 2 ++
    List.replicate (y + z) 3 ++ List.replicate (x + z) 4
  set hi := List.replicate x 5 ++ List.replicate (y + z) 6 ++ List.replicate (x + z) 7 ++
    List.replicate (x + z) 8 ++ List.replicate (u + z) 9
  have hm9 : (pT5 u x y z).m9 = z := rfl
  have hrep : ∀ (k a : ℕ), List.Pairwise (· ≤ ·) (List.replicate k a) := fun k a =>
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hsort : List.Pairwise (· ≤ ·) (lo ++ List.replicate (pT5 u x y z).m9 5 ++ hi) := by
    have hlo : List.Pairwise (· ≤ ·) lo := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (pairwise_le_append
        (hrep _ _) (hrep _ _) (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    have hhi : List.Pairwise (· ≤ ·) hi := by
      refine pairwise_le_append (pairwise_le_append (pairwise_le_append (pairwise_le_append
        (hrep _ _) (hrep _ _) (by intro a ha b hb; rw [List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))
        (hrep _ _) (by intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega)
    refine pairwise_le_append (pairwise_le_append hlo (hrep _ _) ?_) hhi ?_
    · intro a ha b hb; simp only [lo, List.mem_append, List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp only [lo, hi, List.mem_append, List.mem_replicate] at ha hb; omega
  have hlt : ∀ a ∈ lo ++ List.replicate (pT5 u x y z).m9 5 ++ hi, a < 10 := by
    intro a ha; simp only [lo, hi, hm9, List.mem_append, List.mem_replicate] at ha; omega
  have hperm : (diffDigits (pT5 u x y z).posDiffs (pT5 u x y z).m9).Perm
      (lo ++ List.replicate (pT5 u x y z).m9 5 ++ hi) := by
    rw [List.perm_iff_count]; intro v
    have hcnt := DiffCount.diffDigits_count (pT5 u x y z) 9 1 (by omega) (by omega)
      (by simp [DiffCount.cAt, pT5]; omega) (fun u' hu => DiffCount.cAt_eq_zero_of_gt_nine _ hu)
      (by omega) (by omega) (by simp [DiffCount.cAt, pT5]; omega)
      (fun u' _ _ => by omega) v
    by_cases hv : v < 10
    · have hc := hcnt hv
      simp only [lo, hi, hm9, List.count_append, List.count_replicate, beq_iff_eq]
      interval_cases v <;> simp [DiffCount.cAt, pT5] at hc ⊢ <;> omega
    · rw [List.count_eq_zero.mpr (fun hm => by have := diffDigits_lt_ten _ (DiffCount.posDiffs_bounds _) _ _ hm; omega),
        List.count_eq_zero.mpr (fun hm => by have := hlt v hm; omega)]
  have hzip : List.zipWith (· - ·) hi.reverse lo = (pT5 u x y z).posDiffs := by
    have hlo_eq : lo = List.replicate u 0 ++ (List.replicate z 1 ++ (List.replicate x 1 ++
        (List.replicate z 2 ++ (List.replicate x 2 ++ (List.replicate z 3 ++
        (List.replicate y 3 ++ (List.replicate z 4 ++ List.replicate x 4))))))) := by
      simp only [lo, List.append_assoc]
      rw [show x + z = z + x from Nat.add_comm x z, show y + z = z + y from Nat.add_comm y z]
      simp only [List.replicate_add, List.append_assoc]
    have hhi_eq : hi.reverse = List.replicate u 9 ++ (List.replicate z 9 ++ (List.replicate x 8 ++
        (List.replicate z 8 ++ (List.replicate x 7 ++ (List.replicate z 7 ++
        (List.replicate y 6 ++ (List.replicate z 6 ++ List.replicate x 5))))))) := by
      dsimp only [hi]
      simp only [List.reverse_append, List.reverse_replicate]
      simp only [List.replicate_add, List.append_assoc]
    rw [hlo_eq, hhi_eq, hpos]; simp only [List.append_assoc]
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp),
      List.zipWith_append (by simp), List.zipWith_append (by simp)]
    simp [zipWith_replicate_sub]
  exact sound_and_inv_of_decomposition (pT5 u x y z) lo hi hd h1
    (by simp [lo, hr]; omega) (by simp [hi, hr]; omega) hsort hlt hperm hzip

theorem sound_and_inv_InClass (p : DiffCount) (hp : InClass p) :
    toNat p < 10 ^ p.len ∧ numDigits (toNat p) = p.len ∧ kaprekar (toNat p) = toNat p ∧ pOf (toNat p) = p := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩ | ⟨x, hx, y, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ |
    ⟨u, hu, x, hx, y, z, rfl⟩
  · exact sound_T1 x hx
  · exact sound_T2 y
  · exact sound_T3 x y hx
  · exact sound_T4 x y hx hy
  · exact sound_T5 u x y z hu hx

theorem completeness_fixed (m n : ℕ) (hn : 2 ≤ n) (hnd : numDigits m = n) (hkap : kaprekar m = m) :
    ∃ p : DiffCount, InClass p ∧ p.len = n ∧ toNat p = m := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp [numDigits] at hnd; omega
  set l := Nat.digits 10 m
  set s := l.insertionSort (· ≤ ·)
  have hlt10 : ∀ x ∈ l, x < 10 := fun x hx => Nat.digits_lt_base (by omega) hx
  have hs_perm : s.Perm l := List.perm_insertionSort (· ≤ ·) l
  have hs_sort : List.Pairwise (· ≤ ·) s := List.pairwise_insertionSort (· ≤ ·) l
  have hs_lt : ∀ x ∈ s, x < 10 := fun x hx => hlt10 x (hs_perm.subset hx)
  have hs_len : s.length = n := by rw [hs_perm.length_eq]; simpa [numDigits, hm0] using hnd
  have hm_rev_le : Nat.ofDigits 10 s.reverse ≤ Nat.ofDigits 10 s := ofDigits_reverse_le s hs_sort
  have hm_eq_int : ((m : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (n / 2), ((s[n - 1 - i]! : ℤ) - (s[i]! : ℤ)) * (10 ^ (n - 1 - i) - 10 ^ i) := by
    conv_lhs => rw [← hkap]
    have hkap_eq : kaprekar m = Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse := rfl
    rw [hkap_eq, Nat.cast_sub hm_rev_le]
    exact ofDigits_sub_reverse_eq_diff_sum s n hs_len
  set diffs : List ℕ := (List.range (n / 2)).map (fun i => s[n - 1 - i]! - s[i]!)
  have hdiffs_noninc : NonIncList diffs := by
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [diffs, List.length_map, List.length_range] at hi hj
      simp only [diffs, List.getElem_map, List.getElem_range]
      have hi1 : i < s.length := by rw [hs_len]; omega
      have hj1 : j < s.length := by rw [hs_len]; omega
      have hi2 : n - 1 - i < s.length := by rw [hs_len]; omega
      have hj2 : n - 1 - j < s.length := by rw [hs_len]; omega
      rw [getElem!_pos s i hi1, getElem!_pos s j hj1,
        getElem!_pos s (n - 1 - i) hi2, getElem!_pos s (n - 1 - j) hj2]
      have hlo := (List.pairwise_iff_getElem.mp hs_sort) i j hi1 hj1 hij
      have hhi := (List.pairwise_iff_getElem.mp hs_sort) (n - 1 - j) (n - 1 - i) hj2 hi2 (by omega)
      omega
    · intro x hx
      simp only [diffs, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hhi : n - 1 - i < s.length := by rw [hs_len]; omega
      have hmem : s[n - 1 - i]! ∈ s := by rw [getElem!_pos s _ hhi]; exact List.getElem_mem _
      have := hs_lt _ hmem; omega
  let p0 : DiffCount := ⟨diffs.count 1, diffs.count 2, diffs.count 3, diffs.count 4, diffs.count 5,
    diffs.count 6, diffs.count 7, diffs.count 8, diffs.count 9, n - 2 * (diffs.count 1 + diffs.count 2 +
      diffs.count 3 + diffs.count 4 + diffs.count 5 + diffs.count 6 + diffs.count 7 + diffs.count 8 +
      diffs.count 9)⟩
  let pbase : DiffCount := ⟨diffs.count 1, diffs.count 2, diffs.count 3, diffs.count 4, diffs.count 5,
    diffs.count 6, diffs.count 7, diffs.count 8, diffs.count 9, 0⟩
  have hdiffs_dec : diffs = pbase.posDiffs ++ List.replicate (diffs.count 0) 0 :=
    noninc_eq_posDiffs_append diffs hdiffs_noninc
  have hp_pos_eq : p0.posDiffs = pbase.posDiffs := rfl
  have hp_r_eq : p0.r = pbase.r := rfl
  have hr_le : p0.r ≤ n / 2 := by
    have hlen : diffs.length = n / 2 := by simp [diffs]
    have := congrArg List.length hdiffs_dec
    rw [hlen, List.length_append, pbase.posDiffs_length] at this
    omega
  have hp_len : p0.len = n := by
    have hsum : diffs.count 1 + diffs.count 2 + diffs.count 3 + diffs.count 4 + diffs.count 5 +
        diffs.count 6 + diffs.count 7 + diffs.count 8 + diffs.count 9 = p0.r := by
      unfold DiffCount.r; dsimp only [p0]; omega
    have hm9_eq : p0.m9 = n - 2 * p0.r := by
      change n - 2 * (diffs.count 1 + diffs.count 2 + diffs.count 3 + diffs.count 4 + diffs.count 5 +
        diffs.count 6 + diffs.count 7 + diffs.count 8 + diffs.count 9) = n - 2 * p0.r
      rw [hsum]
    unfold DiffCount.len
    rw [hm9_eq]
    omega
  have hr_pos : 1 ≤ p0.r := by
    by_contra h0
    have hr0 : p0.r = 0 := by omega
    have hpb0 : pbase.posDiffs = [] := by rw [← List.length_eq_zero_iff, pbase.posDiffs_length]; exact hr0
    have hdiffs0 : ∀ i ∈ Finset.range (n / 2), s[n - 1 - i]! - s[i]! = 0 := by
      intro i hi
      have hmem : s[n - 1 - i]! - s[i]! ∈ diffs := by
        simp only [diffs, List.mem_map, List.mem_range]; exact ⟨i, Finset.mem_range.mp hi, rfl⟩
      rw [hdiffs_dec, hpb0, List.nil_append, List.mem_replicate] at hmem
      exact hmem.2
    have hm0' : ((m : ℕ) : ℤ) = 0 := by
      rw [hm_eq_int]; refine Finset.sum_eq_zero fun i hi => ?_
      have h1a : i < s.length := by rw [hs_len]; have := Finset.mem_range.mp hi; omega
      have h2a : n - 1 - i < s.length := by rw [hs_len]; have := Finset.mem_range.mp hi; omega
      have hle : s[i]! ≤ s[n - 1 - i]! := by
        rw [getElem!_pos s i h1a, getElem!_pos s (n - 1 - i) h2a]
        exact (List.pairwise_iff_getElem.mp hs_sort) i (n - 1 - i) h1a h2a
          (by have := Finset.mem_range.mp hi; omega)
      have := hdiffs0 i hi
      have hz : ((s[n - 1 - i]! : ℤ) - (s[i]! : ℤ)) = 0 := by omega
      rw [hz]; ring
    omega
  have hdiff : ∀ i < p0.r, s[n - 1 - i]! - s[i]! = p0.posDiffs[i]! := by
    intro i hi
    have hi_d : i < diffs.length := by simp [diffs]; omega
    have he1 : diffs[i]! = s[n - 1 - i]! - s[i]! := by
      rw [getElem!_pos diffs i hi_d]; simp [diffs]
    rw [← he1, hdiffs_dec, hp_pos_eq, list_getElem!_append_left (by rw [pbase.posDiffs_length]; exact hi)]
  have hmid0 : 2 ≤ p0.m9 → s[n - 1 - p0.r]! = s[p0.r]! := by
    intro hm2
    have hpr_lt : p0.r < n / 2 := by unfold DiffCount.len at hp_len; omega
    have h1a : pbase.posDiffs.length ≤ p0.r := by rw [pbase.posDiffs_length]; omega
    have h2a : p0.r < diffs.length := by simp [diffs]; exact hpr_lt
    have he : diffs[p0.r]! = (List.replicate (diffs.count 0) 0)[p0.r - pbase.posDiffs.length]! := by
      conv_lhs => rw [hdiffs_dec]
      exact list_getElem!_append_right h1a
    have hlen_rep : p0.r - pbase.posDiffs.length < (List.replicate (diffs.count 0) 0).length := by
      have := congrArg List.length hdiffs_dec
      rw [List.length_append, show diffs.length = n / 2 by simp [diffs]] at this
      omega
    have hmem : diffs[p0.r]! ∈ List.replicate (diffs.count 0) 0 := by
      rw [he, getElem!_pos (List.replicate (diffs.count 0) 0) _ hlen_rep]; exact List.getElem_mem _
    rw [List.mem_replicate] at hmem
    have heq0 : diffs[p0.r]! = 0 := hmem.2
    rw [getElem!_pos diffs p0.r h2a] at heq0
    simp only [diffs, List.getElem_map, List.getElem_range] at heq0
    have h1b : p0.r < s.length := by rw [hs_len]; omega
    have h2b : n - 1 - p0.r < s.length := by rw [hs_len]; omega
    have hle : s[p0.r]! ≤ s[n - 1 - p0.r]! := by
      rw [getElem!_pos s _ h1b, getElem!_pos s _ h2b]
      exact (List.pairwise_iff_getElem.mp hs_sort) p0.r (n - 1 - p0.r) h1b h2b (by omega)
    omega
  have hmid_zero_tail : ∀ i, p0.r ≤ i → i < n / 2 → s[n - 1 - i]! - s[i]! = 0 := by
    intro i hi1 hi2
    have h1a : pbase.posDiffs.length ≤ i := by rw [pbase.posDiffs_length]; exact hi1
    have h2a : i < diffs.length := by simp [diffs]; exact hi2
    have he : diffs[i]! = (List.replicate (diffs.count 0) 0)[i - pbase.posDiffs.length]! := by
      conv_lhs => rw [hdiffs_dec]
      exact list_getElem!_append_right h1a
    have hlen_rep : i - pbase.posDiffs.length < (List.replicate (diffs.count 0) 0).length := by
      have := congrArg List.length hdiffs_dec
      rw [List.length_append, show diffs.length = n / 2 by simp [diffs]] at this
      omega
    rw [getElem!_pos (List.replicate (diffs.count 0) 0) (i - pbase.posDiffs.length) hlen_rep,
      List.getElem_replicate] at he
    have h1b : diffs[i]! = s[n - 1 - i]! - s[i]! := by
      rw [getElem!_pos diffs i h2a]
      simp only [diffs, List.getElem_map, List.getElem_range]
    omega
  have hm_eq_toNat : toNat p0 = m := by
    suffices hz : ((toNat p0 : ℕ) : ℤ) = ((m : ℕ) : ℤ) by exact_mod_cast hz
    rw [show toNat p0 = Nat.ofDigits 10 (diffDigits p0.posDiffs p0.m9) from rfl,
      ofDigits_diffDigits p0.posDiffs (by rw [← List.length_pos_iff_ne_nil, p0.posDiffs_length]; exact hr_pos)
        p0.posDiffs_bounds p0.m9, p0.posDiffs_length]
    rw [hm_eq_int]
    have hn_half : n / 2 = p0.r + (n / 2 - p0.r) := by omega
    rw [hn_half, Finset.sum_range_add]
    have htail0 : ∑ x ∈ Finset.range (n / 2 - p0.r),
        ((s[n - 1 - (p0.r + x)]! : ℤ) - (s[p0.r + x]! : ℤ)) * (10 ^ (n - 1 - (p0.r + x)) - 10 ^ (p0.r + x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have h1a : p0.r + x < s.length := by rw [hs_len]; omega
      have h2a : n - 1 - (p0.r + x) < s.length := by rw [hs_len]; omega
      have hle : s[p0.r + x]! ≤ s[n - 1 - (p0.r + x)]! := by
        rw [getElem!_pos s _ h1a, getElem!_pos s _ h2a]
        exact (List.pairwise_iff_getElem.mp hs_sort) (p0.r + x) (n - 1 - (p0.r + x)) h1a h2a (by omega)
      have := hmid_zero_tail (p0.r + x) (by omega) (by omega)
      have hz : ((s[n - 1 - (p0.r + x)]! : ℤ) - (s[p0.r + x]! : ℤ)) = 0 := by omega
      rw [hz]; ring
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h1a : i < s.length := by rw [hs_len]; omega
    have h2a : n - 1 - i < s.length := by rw [hs_len]; omega
    have hle : s[i]! ≤ s[n - 1 - i]! := by
      rw [getElem!_pos s i h1a, getElem!_pos s (n - 1 - i) h2a]
      exact (List.pairwise_iff_getElem.mp hs_sort) i (n - 1 - i) h1a h2a (by omega)
    have := hdiff i hi'
    have hlen_eq : 2 * p0.r + p0.m9 = n := hp_len
    rw [← this, hlen_eq]
    push_cast [hle]
    rfl
  have hd_ne : p0.posDiffs ≠ [] := by rw [← List.length_pos_iff_ne_nil, p0.posDiffs_length]; omega
  set dmax := p0.posDiffs[0]!
  set dmin := p0.posDiffs[p0.r - 1]!
  have hdmax_mem : dmax ∈ p0.posDiffs := by
    dsimp only [dmax]
    rw [getElem!_pos p0.posDiffs 0 (by rw [p0.posDiffs_length]; exact hr_pos)]; exact List.getElem_mem _
  have hdmin_mem : dmin ∈ p0.posDiffs := by
    dsimp only [dmin]
    rw [getElem!_pos p0.posDiffs (p0.r - 1) (by rw [p0.posDiffs_length]; omega)]; exact List.getElem_mem _
  have hdmax_b := p0.posDiffs_bounds dmax hdmax_mem
  have hdmin_b := p0.posDiffs_bounds dmin hdmin_mem
  have hmindmax : dmin ≤ dmax := by
    dsimp only [dmin, dmax]
    rw [getElem!_pos p0.posDiffs (p0.r - 1) (by rw [p0.posDiffs_length]; omega),
      getElem!_pos p0.posDiffs 0 (by rw [p0.posDiffs_length]; exact hr_pos)]
    rcases eq_or_lt_of_le (by omega : 0 ≤ p0.r - 1) with heq | hlt
    · simp only [← heq]; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp p0.posDiffs_pairwise_ge) 0 (p0.r - 1)
        (by rw [p0.posDiffs_length]; omega) (by rw [p0.posDiffs_length]; omega) hlt
  have hcmax : 1 ≤ p0.cAt dmax := by rw [← p0.posDiffs_count]; exact List.count_pos_iff.mpr hdmax_mem
  have hcmin : 1 ≤ p0.cAt dmin := by rw [← p0.posDiffs_count]; exact List.count_pos_iff.mpr hdmin_mem
  have habove : ∀ v, dmax < v → p0.cAt v = 0 := by
    intro v hv
    rw [← p0.posDiffs_count, List.count_eq_zero]
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    dsimp only [dmax] at hv
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · rw [getElem!_pos p0.posDiffs 0 (by rw [p0.posDiffs_length]; exact hr_pos)] at hv; omega
    · have hrel := (List.pairwise_iff_getElem.mp p0.posDiffs_pairwise_ge) 0 k
        (by rw [p0.posDiffs_length]; exact hr_pos) hk hk0
      rw [getElem!_pos p0.posDiffs 0 (by rw [p0.posDiffs_length]; exact hr_pos)] at hv
      omega
  have hbelow : ∀ v, 1 ≤ v → v < dmin → p0.cAt v = 0 := by
    intro v _ hv
    rw [← p0.posDiffs_count, List.count_eq_zero]
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    dsimp only [dmin] at hv
    have hk_le : k ≤ p0.r - 1 := by rw [p0.posDiffs_length] at hk; omega
    rcases eq_or_lt_of_le hk_le with rfl | hkl
    · rw [getElem!_pos p0.posDiffs (p0.r - 1) (by rw [p0.posDiffs_length]; omega)] at hv; omega
    · have hrel := (List.pairwise_iff_getElem.mp p0.posDiffs_pairwise_ge) k (p0.r - 1)
        hk (by rw [p0.posDiffs_length]; omega) hkl
      rw [getElem!_pos p0.posDiffs (p0.r - 1) (by rw [p0.posDiffs_length]; omega)] at hv
      omega
  have h1_len : p0.posDiffs.length = 1 → ∀ a ∈ p0.posDiffs, 2 ≤ a := by
    intro hlen a ha
    have hr1 : p0.r = 1 := by rw [← p0.posDiffs_length]; exact hlen
    by_contra hlt2
    have ha1 : a = 1 := by have := p0.posDiffs_bounds a ha; omega
    have hr_1 : p0.posDiffs = [1] := by
      cases hh : p0.posDiffs with
      | nil => simp [hh] at hlen
      | cons b bs =>
        simp [hh] at hlen; subst bs
        simp [hh] at ha; subst ha; rw [ha1]
    have hto_lt : toNat p0 < 10 ^ (n - 1) := by
      have hm_dd : toNat p0 = Nat.ofDigits 10 (diffDigits [1] p0.m9) := by rw [toNat, hr_1]
      have hdd : diffDigits [1] p0.m9 = (9 :: List.replicate p0.m9 9) ++ [0] := by simp [diffDigits]
      have hsub : Nat.ofDigits 10 ((9 :: List.replicate p0.m9 9) ++ [0]) =
          Nat.ofDigits 10 (9 :: List.replicate p0.m9 9) := by
        rw [Nat.ofDigits_append, show Nat.ofDigits 10 [0] = 0 by simp, mul_zero, add_zero]
      have hlt_pow := Nat.ofDigits_lt_base_pow_length (b := 10) (l := 9 :: List.replicate p0.m9 9)
        (by omega) (by intro x hx; simp at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
      have hlen1 : (9 :: List.replicate p0.m9 9).length = 1 + p0.m9 := by simp; omega
      have hpow_le : 1 + p0.m9 ≤ n - 1 := by rw [← hp_len]; unfold DiffCount.len; omega
      have h10 : 10 ^ (1 + p0.m9) ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by omega) hpow_le
      rw [hm_dd, hdd, hsub]; rw [hlen1] at hlt_pow; omega
    have hm_ge : 10 ^ (n - 1) ≤ m := by
      have hdl : (Nat.digits 10 m).length = n := by simpa [numDigits, hm0] using hnd
      have hlog := Nat.length_digits (b := 10) (n := m) (by omega) hm0
      rw [hdl] at hlog
      have : Nat.log 10 m = n - 1 := by omega
      rw [← this]
      exact Nat.pow_log_le_self 10 hm0
    rw [hm_eq_toNat] at hto_lt; omega
  have hdig_eq : Nat.digits 10 m = diffDigits p0.posDiffs p0.m9 := by
    rw [← hm_eq_toNat, toNat]
    exact Nat.digits_ofDigits 10 (by omega) _ (diffDigits_lt_ten _ p0.posDiffs_bounds _)
      (diffDigits_getLast_ne_zero _ hd_ne p0.posDiffs_bounds h1_len _)
  have hs_perm_dd : s.Perm (diffDigits p0.posDiffs p0.m9) := by rw [← hdig_eq]; exact hs_perm
  have hM : ∀ v < 10, s.count v + (if v = dmin then 1 else 0) + (if v + dmax = 9 then 1 else 0) =
      p0.cAt v + (if v ≤ 9 then p0.cAt (9 - v) else 0) + (if v = 9 then p0.m9 else 0) +
        (if v + 1 = dmin then 1 else 0) + (if v + dmax = 10 then 1 else 0) := by
    intro v hv
    rw [hs_perm_dd.count_eq v]
    exact p0.diffDigits_count dmax dmin hdmax_b.1 hdmax_b.2 hcmax habove
      hdmin_b.1 hdmin_b.2 hcmin hbelow v hv
  have hin : InClass p0 := completeness_core s hs_sort hs_lt p0 n hs_len hp_len hr_pos hdiff hmid0
    dmax dmin hdmax_b.1 hdmax_b.2 hcmax habove hdmin_b.1 hdmin_b.2 hcmin hbelow hmindmax hM
  exact ⟨p0, hin, hp_len, hm_eq_toNat⟩

theorem a_eq_aTotal (n : ℕ) : a n = aTotal n := by
  by_cases hn0 : n = 0
  · subst hn0
    have ha0 : a 0 = 0 := by
      unfold a
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ hm
      have h1 := hm.1
      unfold numDigits at h1
      split_ifs at h1 with h0
      have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h0
      have := List.length_pos_iff_ne_nil.mpr hne
      omega
    rw [ha0]
    simp [aTotal, aT0, aT1, aT2, aT3, aT4, aT5]
  · by_cases hn1 : n = 1
    · subst hn1
      have ha1 : a 1 = 1 := by
        unfold a
        have hflt : (Finset.range (10 ^ 1)).filter (fun m => numDigits m = 1 ∧ kaprekar m = m) = {0} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, pow_one, Finset.mem_singleton]
          constructor
          · rintro ⟨hm10, _, hkap⟩
            by_contra hm0
            have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            have hdig : Nat.digits 10 m = [m] :=
              Nat.digits_ofDigits 10 (by omega) [m] (fun x hx => by simp at hx; omega) (by simp; exact hm0)
            have hkap0 : kaprekar m = 0 := by simp [kaprekar, hdig, List.insertionSort]
            omega
          · rintro rfl
            refine ⟨by omega, by simp [numDigits], by simp [kaprekar]⟩
        rw [hflt, Finset.card_singleton]
      rw [ha1]
      simp [aTotal, aT0, aT1, aT2, aT3, aT4, aT5]
    · have hn2 : 2 ≤ n := by omega
      let e1 : List ℕ → DiffCount := fun l => match l with | [k] => pT1 (k + 1) | _ => pT1 1
      let e2 : List ℕ → DiffCount := fun l => match l with | [y] => pT2 y | _ => pT2 0
      let e3 : List ℕ → DiffCount := fun l => match l with | [y, k] => pT3 (k + 1) y | _ => pT3 1 0
      let e4 : List ℕ → DiffCount := fun l => match l with | [k, j] => pT4 (k + 1) (j + 1) | _ => pT4 1 1
      let e5 : List ℕ → DiffCount := fun l => match l with | [y, u1, x1, z] => pT5 (u1 + 1) (x1 + 1) y z | _ => pT5 1 1 0 0
      let s1 : Finset (List ℕ) := if 3 ≤ n then solSet [3] (n - 3) else ∅
      let s2 : Finset (List ℕ) := if 4 ≤ n then solSet [2] (n - 4) else ∅
      let s3 : Finset (List ℕ) := if 9 ≤ n then solSet [2, 9] (n - 9) else ∅
      let s4 : Finset (List ℕ) := if 23 ≤ n then solSet [9, 14] (n - 23) else ∅
      let s5 : Finset (List ℕ) := if 8 ≤ n then solSet [2, 2, 6, 9] (n - 8) else ∅
      have hs1_inj : Set.InjOn e1 s1 := by
        intro a ha b hb hab
        have h3 : 3 ≤ n := by by_contra hlt; simp [s1, hlt] at ha
        simp only [s1, if_pos h3, Finset.mem_coe] at ha hb
        rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp ha).1 with ⟨k1, rfl⟩
        rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp hb).1 with ⟨k2, rfl⟩
        simp only [e1, pT1, DiffCount.mk.injEq] at hab
        have : k1 = k2 := by omega
        subst this; rfl
      have hs2_inj : Set.InjOn e2 s2 := by
        intro a ha b hb hab
        have h4 : 4 ≤ n := by by_contra hlt; simp [s2, hlt] at ha
        simp only [s2, if_pos h4, Finset.mem_coe] at ha hb
        rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp ha).1 with ⟨y1, rfl⟩
        rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp hb).1 with ⟨y2, rfl⟩
        simp only [e2, pT2, DiffCount.mk.injEq] at hab
        have : y1 = y2 := by omega
        subst this; rfl
      have hs3_inj : Set.InjOn e3 s3 := by
        intro a ha b hb hab
        have h9 : 9 ≤ n := by by_contra hlt; simp [s3, hlt] at ha
        simp only [s3, if_pos h9, Finset.mem_coe] at ha hb
        have ha' := (mem_solSet (by simp)).mp ha
        have hb' := (mem_solSet (by simp)).mp hb
        cases a with | nil => simp at ha' | cons a0 as =>
        cases as with | nil => simp at ha' | cons a1 as' =>
        cases as' with | cons _ _ => simp at ha' | nil =>
        cases b with | nil => simp at hb' | cons b0 bs =>
        cases bs with | nil => simp at hb' | cons b1 bs' =>
        cases bs' with | cons _ _ => simp at hb' | nil =>
        simp only [e3, pT3, DiffCount.mk.injEq] at hab
        have h1 : a1 = b1 := by omega
        have h2 : a0 = b0 := by omega
        subst h1; subst h2; rfl
      have hs4_inj : Set.InjOn e4 s4 := by
        intro a ha b hb hab
        have h23 : 23 ≤ n := by by_contra hlt; simp [s4, hlt] at ha
        simp only [s4, if_pos h23, Finset.mem_coe] at ha hb
        have ha' := (mem_solSet (by simp)).mp ha
        have hb' := (mem_solSet (by simp)).mp hb
        cases a with | nil => simp at ha' | cons a0 as =>
        cases as with | nil => simp at ha' | cons a1 as' =>
        cases as' with | cons _ _ => simp at ha' | nil =>
        cases b with | nil => simp at hb' | cons b0 bs =>
        cases bs with | nil => simp at hb' | cons b1 bs' =>
        cases bs' with | cons _ _ => simp at hb' | nil =>
        simp only [e4, pT4, DiffCount.mk.injEq] at hab
        have h1 : a0 = b0 := by omega
        have h2 : a1 = b1 := by omega
        subst h1; subst h2; rfl
      have hs5_inj : Set.InjOn e5 s5 := by
        intro a ha b hb hab
        have h8 : 8 ≤ n := by by_contra hlt; simp [s5, hlt] at ha
        simp only [s5, if_pos h8, Finset.mem_coe] at ha hb
        have ha' := (mem_solSet (by simp)).mp ha
        have hb' := (mem_solSet (by simp)).mp hb
        cases a with | nil => simp at ha' | cons a0 a1s =>
        cases a1s with | nil => simp at ha' | cons a1 a2s =>
        cases a2s with | nil => simp at ha' | cons a2 a3s =>
        cases a3s with | nil => simp at ha' | cons a3 a4s =>
        cases a4s with | cons _ _ => simp at ha' | nil =>
        cases b with | nil => simp at hb' | cons b0 b1s =>
        cases b1s with | nil => simp at hb' | cons b1 b2s =>
        cases b2s with | nil => simp at hb' | cons b2 b3s =>
        cases b3s with | nil => simp at hb' | cons b3 b4s =>
        cases b4s with | cons _ _ => simp at hb' | nil =>
        simp only [e5, pT5, DiffCount.mk.injEq] at hab
        have h0 : a0 = b0 := by omega
        have h1 : a1 = b1 := by omega
        have h2 : a2 = b2 := by omega
        have h3 : a3 = b3 := by omega
        subst h0; subst h1; subst h2; subst h3; rfl
      let u1 := s1.image e1
      let u2 := s2.image e2
      let u3 := s3.image e3
      let u4 := s4.image e4
      let u5 := s5.image e5
      let U := u1 ∪ u2 ∪ u3 ∪ u4 ∪ u5
      have hU_mem : ∀ p, p ∈ U ↔ InClass p ∧ p.len = n := by
        intro p
        have h1 : p ∈ u1 ↔ (∃ x ≥ 1, p = pT1 x) ∧ p.len = n := by
          simp only [u1, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have h3 : 3 ≤ n := by by_contra hlt; simp [s1, hlt] at ha
            simp only [s1, if_pos h3] at ha
            have ha' := (mem_solSet (by simp)).mp ha
            rcases List.length_eq_one_iff.mp ha'.1 with ⟨k, rfl⟩
            simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero] at ha'
            refine ⟨⟨k + 1, by omega, rfl⟩, ?_⟩
            simp [e1, pT1, DiffCount.len, DiffCount.r]; omega
          · rintro ⟨⟨x, hx, rfl⟩, hlen⟩
            have h3 : 3 ≤ n := by simp [pT1, DiffCount.len, DiffCount.r] at hlen; omega
            refine ⟨[x - 1], ?_, ?_⟩
            · simp only [s1, if_pos h3]
              refine (mem_solSet (by simp)).mpr ⟨rfl, ?_⟩
              simp [List.zipWith_cons_cons, pT1, DiffCount.len, DiffCount.r] at hlen ⊢
              omega
            · simp [e1, Nat.sub_add_cancel hx]
        have h2 : p ∈ u2 ↔ (∃ y : ℕ, p = pT2 y) ∧ p.len = n := by
          simp only [u2, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have h4 : 4 ≤ n := by by_contra hlt; simp [s2, hlt] at ha
            simp only [s2, if_pos h4] at ha
            have ha' := (mem_solSet (by simp)).mp ha
            rcases List.length_eq_one_iff.mp ha'.1 with ⟨y, rfl⟩
            simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero] at ha'
            refine ⟨⟨y, rfl⟩, ?_⟩
            simp [e2, pT2, DiffCount.len, DiffCount.r]; omega
          · rintro ⟨⟨y, rfl⟩, hlen⟩
            have h4 : 4 ≤ n := by simp [pT2, DiffCount.len, DiffCount.r] at hlen; omega
            refine ⟨[y], ?_, rfl⟩
            simp only [s2, if_pos h4]
            refine (mem_solSet (by simp)).mpr ⟨rfl, ?_⟩
            simp [List.zipWith_cons_cons, pT2, DiffCount.len, DiffCount.r] at hlen ⊢
            omega
        have h3 : p ∈ u3 ↔ (∃ x ≥ 1, ∃ y : ℕ, p = pT3 x y) ∧ p.len = n := by
          simp only [u3, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have h9 : 9 ≤ n := by by_contra hlt; simp [s3, hlt] at ha
            simp only [s3, if_pos h9] at ha
            have ha' := (mem_solSet (by simp)).mp ha
            cases a with | nil => simp at ha' | cons y as =>
            cases as with | nil => simp at ha' | cons k as' =>
            cases as' with | cons _ _ => simp at ha' | nil =>
            simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero] at ha'
            refine ⟨⟨k + 1, by omega, y, rfl⟩, ?_⟩
            simp [e3, pT3, DiffCount.len, DiffCount.r]; omega
          · rintro ⟨⟨x, hx, y, rfl⟩, hlen⟩
            have h9 : 9 ≤ n := by simp [pT3, DiffCount.len, DiffCount.r] at hlen; omega
            refine ⟨[y, x - 1], ?_, ?_⟩
            · simp only [s3, if_pos h9]
              refine (mem_solSet (by simp)).mpr ⟨rfl, ?_⟩
              simp [List.zipWith_cons_cons, pT3, DiffCount.len, DiffCount.r] at hlen ⊢
              omega
            · simp [e3, Nat.sub_add_cancel hx]
        have h4 : p ∈ u4 ↔ (∃ x ≥ 1, ∃ y ≥ 1, p = pT4 x y) ∧ p.len = n := by
          simp only [u4, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have h23 : 23 ≤ n := by by_contra hlt; simp [s4, hlt] at ha
            simp only [s4, if_pos h23] at ha
            have ha' := (mem_solSet (by simp)).mp ha
            cases a with | nil => simp at ha' | cons k as =>
            cases as with | nil => simp at ha' | cons j as' =>
            cases as' with | cons _ _ => simp at ha' | nil =>
            simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero] at ha'
            refine ⟨⟨k + 1, by omega, j + 1, by omega, rfl⟩, ?_⟩
            simp [e4, pT4, DiffCount.len, DiffCount.r]; omega
          · rintro ⟨⟨x, hx, y, hy, rfl⟩, hlen⟩
            have h23 : 23 ≤ n := by simp [pT4, DiffCount.len, DiffCount.r] at hlen; omega
            refine ⟨[x - 1, y - 1], ?_, ?_⟩
            · simp only [s4, if_pos h23]
              refine (mem_solSet (by simp)).mpr ⟨rfl, ?_⟩
              simp [List.zipWith_cons_cons, pT4, DiffCount.len, DiffCount.r] at hlen ⊢
              omega
            · simp [e4, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
        have h5 : p ∈ u5 ↔ (∃ u ≥ 1, ∃ x ≥ 1, ∃ y z : ℕ, p = pT5 u x y z) ∧ p.len = n := by
          simp only [u5, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have h8 : 8 ≤ n := by by_contra hlt; simp [s5, hlt] at ha
            simp only [s5, if_pos h8] at ha
            have ha' := (mem_solSet (by simp)).mp ha
            cases a with | nil => simp at ha' | cons y as1 =>
            cases as1 with | nil => simp at ha' | cons u1 as2 =>
            cases as2 with | nil => simp at ha' | cons x1 as3 =>
            cases as3 with | nil => simp at ha' | cons z as4 =>
            cases as4 with | cons _ _ => simp at ha' | nil =>
            simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero] at ha'
            refine ⟨⟨u1 + 1, by omega, x1 + 1, by omega, y, z, rfl⟩, ?_⟩
            simp [e5, pT5, DiffCount.len, DiffCount.r]; omega
          · rintro ⟨⟨u, hu, x, hx, y, z, rfl⟩, hlen⟩
            have h8 : 8 ≤ n := by simp [pT5, DiffCount.len, DiffCount.r] at hlen; omega
            refine ⟨[y, u - 1, x - 1, z], ?_, ?_⟩
            · simp only [s5, if_pos h8]
              refine (mem_solSet (by simp)).mpr ⟨rfl, ?_⟩
              simp [List.zipWith_cons_cons, pT5, DiffCount.len, DiffCount.r] at hlen ⊢
              omega
            · simp [e5, Nat.sub_add_cancel hu, Nat.sub_add_cancel hx]
        simp only [U, Finset.mem_union, h1, h2, h3, h4, h5]
        unfold InClass pT1 pT2 pT3 pT4 pT5
        constructor
        · rintro ((((⟨h, hl⟩ | ⟨h, hl⟩) | ⟨h, hl⟩) | ⟨h, hl⟩) | ⟨h, hl⟩)
          · exact ⟨Or.inl h, hl⟩
          · exact ⟨Or.inr (Or.inl h), hl⟩
          · exact ⟨Or.inr (Or.inr (Or.inl h)), hl⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), hl⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), hl⟩
        · rintro ⟨h, hl⟩
          rcases h with h | h | h | h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hl⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hl⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨h, hl⟩))
          · exact Or.inl (Or.inr ⟨h, hl⟩)
          · exact Or.inr ⟨h, hl⟩
      have hdisj : ∀ (A B : Finset DiffCount),
          (∀ p ∈ A, ∀ q ∈ B, p ≠ q) → Disjoint A B := fun A B h =>
        Finset.disjoint_left.mpr fun p hpA hpB => h p hpA p hpB rfl
      have hU_card : U.card = s1.card + s2.card + s3.card + s4.card + s5.card := by
        have hp1 : ∀ p ∈ u1, p.c5 ≥ 1 ∧ p.c6 = 0 ∧ p.c8 = 0 ∧ p.c9 = 0 := by
          intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨a, ha, rfl⟩
          have h3 : 3 ≤ n := by by_contra hlt; simp [s1, hlt] at ha
          simp only [s1, if_pos h3] at ha
          rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp ha).1 with ⟨k, rfl⟩
          simp [e1, pT1]
        have hp2 : ∀ p ∈ u2, p.c6 = 1 ∧ p.c5 = 0 ∧ p.c8 = 0 ∧ p.c9 = 0 := by
          intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨a, ha, rfl⟩
          have h4 : 4 ≤ n := by by_contra hlt; simp [s2, hlt] at ha
          simp only [s2, if_pos h4] at ha
          rcases List.length_eq_one_iff.mp ((mem_solSet (by simp)).mp ha).1 with ⟨y, rfl⟩
          simp [e2, pT2]
        have hp3 : ∀ p ∈ u3, p.c8 ≥ 1 ∧ p.c7 = 0 ∧ p.c9 = 0 := by
          intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨a, ha, rfl⟩
          have h9 : 9 ≤ n := by by_contra hlt; simp [s3, hlt] at ha
          simp only [s3, if_pos h9] at ha
          have ha' := (mem_solSet (by simp)).mp ha
          cases a with | nil => simp at ha' | cons _ as => cases as with | nil => simp at ha' | cons _ as' =>
          cases as' with | cons _ _ => simp at ha' | nil => simp [e3, pT3]
        have hp4 : ∀ p ∈ u4, p.c8 ≥ 1 ∧ p.c7 ≥ 2 ∧ p.c9 = 0 := by
          intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨a, ha, rfl⟩
          have h23 : 23 ≤ n := by by_contra hlt; simp [s4, hlt] at ha
          simp only [s4, if_pos h23] at ha
          have ha' := (mem_solSet (by simp)).mp ha
          cases a with | nil => simp at ha' | cons _ as => cases as with | nil => simp at ha' | cons _ as' =>
          cases as' with | cons _ _ => simp at ha' | nil => simp [e4, pT4]
        have hp5 : ∀ p ∈ u5, p.c9 ≥ 1 := by
          intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨a, ha, rfl⟩
          have h8 : 8 ≤ n := by by_contra hlt; simp [s5, hlt] at ha
          simp only [s5, if_pos h8] at ha
          have ha' := (mem_solSet (by simp)).mp ha
          cases a with | nil => simp at ha' | cons _ a1 => cases a1 with | nil => simp at ha' | cons _ a2 =>
          cases a2 with | nil => simp at ha' | cons _ a3 => cases a3 with | nil => simp at ha' | cons _ a4 =>
          cases a4 with | cons _ _ => simp at ha' | nil => simp [e5, pT5]
        have d12 : Disjoint u1 u2 := hdisj _ _ fun p hA q hB heq => by
          have := hp1 p hA; have := hp2 q hB; rw [heq] at *; omega
        have d12_3 : Disjoint (u1 ∪ u2) u3 := hdisj _ _ fun p hA q hB heq => by
          rw [Finset.mem_union] at hA; have hq := hp3 q hB
          rcases hA with hA | hA <;> [have := hp1 p hA; have := hp2 p hA] <;> (rw [heq] at *; omega)
        have d123_4 : Disjoint (u1 ∪ u2 ∪ u3) u4 := hdisj _ _ fun p hA q hB heq => by
          simp only [Finset.mem_union] at hA; have hq := hp4 q hB
          rcases hA with (hA | hA) | hA <;>
            [have := hp1 p hA; have := hp2 p hA; have := hp3 p hA] <;> (rw [heq] at *; omega)
        have d1234_5 : Disjoint (u1 ∪ u2 ∪ u3 ∪ u4) u5 := hdisj _ _ fun p hA q hB heq => by
          simp only [Finset.mem_union] at hA; have hq := hp5 q hB
          rcases hA with ((hA | hA) | hA) | hA <;>
            [have := hp1 p hA; have := hp2 p hA; have := hp3 p hA; have := hp4 p hA] <;>
            (rw [heq] at *; omega)
        rw [Finset.card_union_of_disjoint d1234_5, Finset.card_union_of_disjoint d123_4,
          Finset.card_union_of_disjoint d12_3, Finset.card_union_of_disjoint d12]
        rw [Finset.card_image_of_injOn hs1_inj, Finset.card_image_of_injOn hs2_inj,
          Finset.card_image_of_injOn hs3_inj, Finset.card_image_of_injOn hs4_inj,
          Finset.card_image_of_injOn hs5_inj]
      have himg : U.image toNat = (Finset.range (10 ^ n)).filter (fun m => numDigits m = n ∧ kaprekar m = m) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, hU_mem]
        constructor
        · rintro ⟨p, ⟨hp, hlen⟩, rfl⟩
          have hs := sound_and_inv_InClass p hp
          rw [hlen] at hs
          exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
        · rintro ⟨_, hnd, hkap⟩
          rcases completeness_fixed m n hn2 hnd hkap with ⟨p, hp, hlen, rfl⟩
          exact ⟨p, ⟨hp, hlen⟩, rfl⟩
      have htoNat_inj : Set.InjOn toNat U := by
        intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, hU_mem] at hp1 hp2
        have h1 := (sound_and_inv_InClass p1 hp1.1).2.2.2
        have h2 := (sound_and_inv_InClass p2 hp2.1).2.2.2
        rw [← h1, ← h2, heq]
      have ha_eq : a n = U.card := by
        unfold a
        rw [← himg, Finset.card_image_of_injOn htoNat_inj]
      rw [ha_eq, hU_card]
      have hs1_c : s1.card = aT1 n := by simp [s1, aT1]; split_ifs <;> simp
      have hs2_c : s2.card = aT2 n := by simp [s2, aT2]; split_ifs <;> simp
      have hs3_c : s3.card = aT3 n := by simp [s3, aT3]; split_ifs <;> simp
      have hs4_c : s4.card = aT4 n := by simp [s4, aT4]; split_ifs <;> simp
      have hs5_c : s5.card = aT5 n := by simp [s5, aT5]; split_ifs <;> simp
      have ha0 : aT0 n = 0 := by simp [aT0, hn1]
      rw [hs1_c, hs2_c, hs3_c, hs4_c, hs5_c, aTotal, ha0, zero_add]

/-! ## Section 6: Final theorem matching OMA.S_oeis_a164733.main -/

theorem main_proof :
    (∀ n : ℕ, 33 < n → (a n : ℤ) =
        a (n - 2) + a (n - 6) - a (n - 8) + a (n - 9) - a (n - 11) + a (n - 14) - a (n
        - 15) - a (n - 16) + a (n - 17) - a (n - 20) + a (n - 22) - a (n - 23) + a (n
        - 25) + a (n - 29) - a (n - 31)) ∧
    mk (fun n => (a n : ℤ)) * (X ^ 31 - X ^ 29 - X ^ 25 + X ^ 23 - X ^ 22 + X ^ 20 - X ^ 17 + X ^ 16 + X ^ 15 - X ^ 14 + X ^ 11 -
        X ^ 9 + X ^ 8 - X ^ 6 - X ^ 2 + 1) =
      (X * (-X ^ 32 + X ^ 31 - X ^ 29 + X ^ 28 - X ^ 27 + X ^ 26 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + X ^ 21 +
        X ^ 20 + 2 * X ^ 18 - X ^ 17 + X ^ 16 + 2 * X ^ 15 - 3 * X ^ 14 + 2 * X ^ 13 - X ^ 12 + X ^ 11 -
        X ^ 9 + 2 * X ^ 8 - X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 + 1) : PowerSeries ℤ) := by
  have hmk : mk (fun n => (a n : ℤ)) = mk (fun n => (aTotal n : ℤ)) := by
    ext n; simp [a_eq_aTotal]
  have hgf : mk (fun n => (a n : ℤ)) * D_wu = N_wu := by
    rw [hmk]; exact aTotal_gf
  refine ⟨?_, ?_⟩
  · simpa using recur_of_gf (fun n => (a n : ℤ)) hgf
  · simpa [D_wu, N_wu] using hgf

end OMA.P164733

theorem OMA.solution : type_of% @OMA.S_oeis_a164733.main := OMA.P164733.main_proof
