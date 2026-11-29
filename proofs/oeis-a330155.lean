import OMAStatements.S_oeis_a330155

/-!
Proof of `OMA.S_oeis_a330155.main`:
Because `step` acts purely positionally on a finite list, the entry removed at step `k`
from `List.range' 1 n` satisfies the positional recurrence
`T n 1 = (n + 1) / 2` and `T n k = fStep n (T (n - 1) (k - 1))` for `2 ≤ k ≤ n`,
where `fStep len j = if j = 1 then len else if j ≤ (len + 1) / 2 then j - 1 else j`.
Using `C m x = G m * (3 ^ x - 1) + z m` and the diagonal identity `m + C m x = 3 * D m x + 1`
(for `x ≥ 1`) together with `m + z m = G m + 1`, we verify that `S m k` satisfies the exact
same recurrence `S m k = fStep (m + k - 1) (S m (k - 1))`, proving `T (m + k - 1) k = S m k`
for all `m, k ≥ 1`, from which the prefix and `1`-position identities follow directly.
-/

namespace OMA.OeisA330155

open OMA.S_oeis_a330155

private def fStep (len j : ℕ) : ℕ :=
  if j = 1 then len else if j ≤ (len + 1) / 2 then j - 1 else j

private lemma step_map (g : ℕ → ℕ) (l : List ℕ) :
    step (l.map g) = (step l).map g := by
  unfold step
  rw [List.length_map, List.eraseIdx_map, ← List.map_reverse]
  cases (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse with
  | nil => rfl
  | cons b rest =>
    simp [List.map_reverse]

private lemma step_iter_map (g : ℕ → ℕ) :
    ∀ (r : ℕ) (l : List ℕ), step^[r] (l.map g) = (step^[r] l).map g
  | 0, _ => rfl
  | r + 1, l => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_iter_map g r l, step_map]

private lemma length_step (l : List ℕ) : (step l).length = l.length - 1 := by
  by_cases hl : l.length = 0
  · rw [List.length_eq_zero_iff] at hl
    subst hl
    rfl
  · have hmid : (l.length + 1) / 2 - 1 < l.length := by omega
    have hlen : (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse.length = l.length - 1 := by
      rw [List.length_reverse, List.length_eraseIdx, if_pos hmid]
    unfold step
    cases hu : (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse with
    | nil =>
      rw [hu, List.length_nil] at hlen
      dsimp only
      rw [List.length_nil]
      exact hlen
    | cons b rest =>
      rw [hu, List.length_cons] at hlen
      dsimp only [List.length_cons]
      rw [List.length_reverse]
      exact hlen

private lemma length_step_iter :
    ∀ (r : ℕ) (l : List ℕ), (step^[r] l).length = l.length - r
  | 0, l => by simp
  | r + 1, l => by
    rw [Function.iterate_succ_apply', length_step, length_step_iter r l]
    omega

private lemma step_range'_one (n : ℕ) (hn : 2 ≤ n) :
    step (List.range' 1 n) = (List.range' 1 (n - 1)).map (fStep n) := by
  let l := List.range' 1 n
  let mid := (l.length + 1) / 2 - 1
  let xs := l.eraseIdx mid
  have hl : l.length = n := List.length_range'
  have hmid_lt : mid < l.length := by dsimp [mid]; omega
  have hmid_le : mid ≤ n - 2 := by dsimp [mid]; omega
  have hxs_len : xs.length = n - 1 := by
    dsimp [xs]
    rw [List.length_eraseIdx, if_pos hmid_lt, hl]
  have hlen_lhs : (step l).length = n - 1 := by
    rw [length_step, hl]
  have hlen_rhs : ((List.range' 1 (n - 1)).map (fStep n)).length = n - 1 := by
    rw [List.length_map, List.length_range']
  refine List.ext_getElem (hlen_lhs.trans hlen_rhs.symm) ?_
  intro i hi1 hi2
  have hi : i < n - 1 := by omega
  have hrev_len : xs.reverse.length = n - 1 := by rw [List.length_reverse, hxs_len]
  have hstep_def : step l = match xs.reverse with | [] => [] | b :: rest => b :: rest.reverse := rfl
  cases hu : xs.reverse with
  | nil =>
    rw [hu, List.length_nil] at hrev_len
    omega
  | cons b rest =>
    have hstep_eq : step l = b :: rest.reverse := by rw [hstep_def, hu]
    have hxs_eq : xs = rest.reverse ++ [b] := by
      have h' := congrArg List.reverse hu
      simpa using h'
    have hrest_len : rest.length = n - 2 := by
      rw [hu, List.length_cons] at hrev_len
      omega
    have hrhs : ((List.range' 1 (n - 1)).map (fStep n))[i]'hi2 = fStep n (1 + i) := by
      rw [List.getElem_map, List.getElem_range']
      ring_nf
    simp only [l] at hstep_eq
    simp only [hstep_eq, hrhs]
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      have hb_eq : b = xs[n - 2]'(by omega) := by
        have h0 : (b :: rest)[0]'(by simp) = xs.reverse[0]'(by rw [hu]; simp) := by
          simp [hu]
        rw [List.getElem_reverse] at h0
        simp only [List.getElem_cons_zero, hxs_len, Nat.sub_zero] at h0
        simp only [show n - 1 - 1 = n - 2 by omega] at h0
        exact h0
      rw [hb_eq]
      dsimp [xs]
      rw [List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx, if_pos hmid_lt, hl]; omega)
        hmid_le]
      rw [List.getElem_range']
      simp [fStep]
      omega
    | succ r =>
      dsimp only [List.getElem_cons_succ]
      have hrest_idx : rest.reverse[r]'(by rw [List.length_reverse]; omega) =
          xs[r]'(by rw [hxs_len]; omega) := by
        have h1 : (rest.reverse ++ [b])[r]'(by rw [← hxs_eq, hxs_len]; omega) =
            rest.reverse[r]'(by rw [List.length_reverse]; omega) :=
          List.getElem_append_left (by rw [List.length_reverse]; omega)
        rw [← h1]
        congr 1
        exact hxs_eq.symm
      rw [hrest_idx]
      dsimp [xs]
      by_cases hr : r < mid
      · rw [List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx, if_pos hmid_lt, hl]; omega) hr]
        rw [List.getElem_range']
        have hle : 1 + (r + 1) ≤ (n + 1) / 2 := by
          dsimp [mid] at hr
          rw [hl] at hr
          omega
        simp [fStep, if_pos hle]
        omega
      · have hge : mid ≤ r := Nat.le_of_not_lt hr
        rw [List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx, if_pos hmid_lt, hl]; omega) hge]
        rw [List.getElem_range']
        have hnotle : ¬ (1 + (r + 1) ≤ (n + 1) / 2) := by
          dsimp [mid] at hr
          rw [hl] at hr
          omega
        simp [fStep, hnotle]

private lemma T_one (n : ℕ) (hn : 1 ≤ n) : T n 1 = (n + 1) / 2 := by
  unfold T
  simp only [Nat.sub_self, Function.iterate_zero, id_eq, List.length_range']
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_range']; omega)]
  rw [List.getElem_range']
  simp
  omega

private lemma T_succ (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    T n k = fStep n (T (n - 1) (k - 1)) := by
  unfold T
  dsimp only
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hk2 : k - 1 - 1 = k - 2 := by omega
  conv_lhs => rw [hk1, Function.iterate_succ_apply, step_range'_one n (by omega), step_iter_map]
  rw [hk2]
  set L := step^[k - 2] (List.range' 1 (n - 1))
  have hLlen : L.length = n - k + 1 := by
    dsimp [L]
    rw [length_step_iter, List.length_range']
    omega
  have hLpos : 1 ≤ L.length := by omega
  have hmid : (L.length + 1) / 2 - 1 < L.length := by omega
  rw [List.length_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hmid)]
  rw [List.getElem_map]
  dsimp only [Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid]
  rfl

private lemma B_eq (m x : ℕ) : B m x = G m * (3 ^ x - 1) := by
  induction x with
  | zero => simp [B]
  | succ x ih =>
    rw [B, Finset.sum_range_succ, ← B, ih]
    set q := 3 ^ x - 1
    have hpow : 3 ^ x = q + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_pow x 3 (by decide))).symm
    have hpow1 : 3 ^ (x + 1) - 1 = 3 * q + 2 := by
      have h3 : 3 ^ (x + 1) = 3 * q + 3 := by
        rw [pow_succ', hpow]
        ring
      omega
    rw [hpow1, hpow]
    ring

private lemma C_eq (m x : ℕ) : C m x = G m * (3 ^ x - 1) + z m := by
  cases x with
  | zero => simp [C]
  | succ x =>
    rw [C, if_neg (Nat.succ_ne_zero x), B_eq]

private lemma G_pos (m : ℕ) (_hm : 1 ≤ m) : 1 ≤ G m := by
  unfold G
  split_ifs <;> omega

private lemma z_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ z m := by
  unfold z
  omega

private lemma C_strictMono (m : ℕ) (hm : 1 ≤ m) : StrictMono (C m) := by
  refine strictMono_nat_of_lt_succ fun x => ?_
  rw [C_eq, C_eq]
  have hG : 1 ≤ G m := G_pos m hm
  set q := 3 ^ x - 1
  have hpow : 3 ^ x = q + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow x 3 (by decide))).symm
  have hpow1 : 3 ^ (x + 1) - 1 = 3 * q + 2 := by
    have h3 : 3 ^ (x + 1) = 3 * q + 3 := by
      rw [pow_succ', hpow]
      ring
    omega
  rw [hpow1]
  nlinarith

private lemma C_succ (m x : ℕ) : C m (x + 1) = C m x + 2 * D m (x + 1) := by
  rw [C_eq, C_eq, D, Nat.add_sub_cancel]
  set q := 3 ^ x - 1
  have hpow : 3 ^ x = q + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow x 3 (by decide))).symm
  have hpow1 : 3 ^ (x + 1) - 1 = 3 * q + 2 := by
    have h3 : 3 ^ (x + 1) = 3 * q + 3 := by
      rw [pow_succ', hpow]
      ring
    omega
  rw [hpow1, hpow]
  ring

private lemma add_C_eq (m x : ℕ) (hm : 1 ≤ m) (hx : 1 ≤ x) :
    m + C m x = 3 * D m x + 1 := by
  rw [C_eq, D]
  have hpowx : 3 ^ x = 3 * 3 ^ (x - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hx, pow_succ']
  set p := 3 ^ (x - 1) - 1
  have hpow1 : 3 ^ (x - 1) = p + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow (x - 1) 3 (by decide))).symm
  rw [hpowx, hpow1]
  have h3p : 3 * (p + 1) - 1 = 3 * p + 2 := by omega
  rw [h3p]
  unfold G z
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqm : m = 2 * q := by omega
    have hq1 : 1 ≤ q := by omega
    have hmod : m % 2 = 0 := by omega
    have hz : (m + 1) / 2 = q := by omega
    have hm2 : (m - 2) / 2 = q - 1 := by omega
    rw [if_pos hmod, hz, hm2]
    set q1 := q - 1
    have hqeq : q = q1 + 1 := (Nat.sub_add_cancel hq1).symm
    rw [hqm, hqeq]
    ring
  · have hqm : m = 2 * q + 1 := by omega
    have hmod : m % 2 ≠ 0 := by omega
    have hz : (m + 1) / 2 = q + 1 := by omega
    have hm1 : (m - 1) / 2 = q := by omega
    rw [if_neg hmod, hz, hm1, hqm]
    ring

private lemma add_z_eq (m : ℕ) (hm : 1 ≤ m) : m + z m = G m + 1 := by
  unfold z G
  split_ifs <;> omega

private lemma y_spec (m k x : ℕ) (hm : 1 ≤ m)
    (hlo : x = 0 ∨ C m (x - 1) < k) (hhi : k ≤ C m x) : y m k = x := by
  unfold y
  refine le_antisymm (Nat.sInf_le hhi) ?_
  by_contra hlt
  have hlt' : sInf {t : ℕ | k ≤ C m t} < x := Nat.lt_of_not_le hlt
  have hmem : k ≤ C m (sInf {t : ℕ | k ≤ C m t}) := by
    exact Nat.sInf_mem (show {t : ℕ | k ≤ C m t}.Nonempty from ⟨x, hhi⟩)
  rcases hlo with rfl | hprev
  · omega
  · have hle : sInf {t : ℕ | k ≤ C m t} ≤ x - 1 := by omega
    have hmono : C m (sInf {t : ℕ | k ≤ C m t}) ≤ C m (x - 1) :=
      (C_strictMono m hm).monotone hle
    omega

private lemma y_mem (m k : ℕ) (hm : 1 ≤ m) : k ≤ C m (y m k) := by
  have hne : {x : ℕ | k ≤ C m x}.Nonempty := by
    refine ⟨k, le_trans ?_ ((C_strictMono m hm).id_le k)⟩
    exact le_refl k
  exact Nat.sInf_mem hne

private lemma y_pred_lt (m k : ℕ) (hm : 1 ≤ m) (hk : z m < k) :
    1 ≤ y m k ∧ C m (y m k - 1) < k := by
  have hle : k ≤ C m (y m k) := y_mem m k hm
  have hypos : 1 ≤ y m k := by
    by_contra hy0
    have hy : y m k = 0 := by omega
    rw [hy, C_eq] at hle
    simp only [pow_zero, Nat.sub_self, mul_zero, zero_add] at hle
    omega
  refine ⟨hypos, ?_⟩
  by_contra hnot
  have hprev : k ≤ C m (y m k - 1) := Nat.le_of_not_lt hnot
  have hs : y m k ≤ y m k - 1 := Nat.sInf_le hprev
  omega

private lemma S_C_eq (m x : ℕ) (hm : 1 ≤ m) : S m (C m x) = 1 := by
  cases x with
  | zero =>
    unfold S
    have hc : C m 0 = z m := by simp [C]
    rw [hc, if_pos (le_refl _)]
    omega
  | succ x =>
    unfold S
    have hz : z m < C m (x + 1) := by
      have hlt := C_strictMono m hm (Nat.zero_lt_succ x)
      simpa [C] using hlt
    rw [if_neg (by omega)]
    have hy : y m (C m (x + 1)) = x + 1 :=
      y_spec m (C m (x + 1)) (x + 1) hm
        (Or.inr ((C_strictMono m hm) (Nat.lt_succ_self x))) (le_refl _)
    rw [hy, Nat.sub_self]
    have hD : 1 ≤ D m (x + 1) := by
      rw [D]
      exact Nat.mul_pos (G_pos m hm) (Nat.one_le_pow _ 3 (by decide))
    rw [if_neg (by omega)]

private lemma S_recurrence (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    S m k = fStep (m + k - 1) (S m (k - 1)) := by
  by_cases hkz : k ≤ z m
  · unfold S fStep
    have hk1z : k - 1 ≤ z m := by omega
    rw [if_pos hkz, if_pos hk1z]
    have h1 : z m - (k - 1) + 1 ≠ 1 := by omega
    have h2 : z m - (k - 1) + 1 ≤ ((m + k - 1) + 1) / 2 := by
      unfold z at hkz ⊢
      omega
    rw [if_neg h1, if_pos h2]
    omega
  · have hzm : z m < k := Nat.lt_of_not_le hkz
    by_cases hfirst : k = z m + 1
    · subst hfirst
      have hkm1 : z m + 1 - 1 = C m 0 := by simp [C]
      have hSk1 : S m (z m + 1 - 1) = 1 := by
        rw [hkm1]
        exact S_C_eq m 0 hm
      rw [hSk1, fStep, if_pos rfl]
      unfold S
      have hnotz : ¬ z m + 1 ≤ z m := by omega
      rw [if_neg hnotz]
      have hy : y m (z m + 1) = 1 := by
        refine y_spec m (z m + 1) 1 hm (Or.inr ?_) ?_
        · simp [C]
        · rw [C_succ, C_eq]
          have hD : 1 ≤ D m 1 := by rw [D]; simpa using G_pos m hm
          simp only [pow_zero, Nat.sub_self, mul_zero, zero_add]
          omega
      rw [hy]
      have hCD : D m 1 ≤ C m 1 - (z m + 1) := by
        have hC1 : C m 1 = z m + 2 * D m 1 := by
          have := C_succ m 0
          simpa [C] using this
        have hD1 : 1 ≤ D m 1 := by rw [D]; simpa using G_pos m hm
        omega
      rw [if_pos hCD, D]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have := add_z_eq m hm
      omega
    · have hk1z : z m < k - 1 := by omega
      obtain ⟨hxpos, hprev⟩ := y_pred_lt m (k - 1) hm hk1z
      set x := y m (k - 1)
      have hcurr : k - 1 ≤ C m x := y_mem m (k - 1) hm
      have hDpos : 1 ≤ D m x := by
        rw [D]
        exact Nat.mul_pos (G_pos m hm) (Nat.one_le_pow _ 3 (by decide))
      have hmC : m + C m x = 3 * D m x + 1 := add_C_eq m x hm hxpos
      by_cases htop : k - 1 = C m x
      · have hSk1 : S m (k - 1) = 1 := by
          rw [htop]
          exact S_C_eq m x hm
        rw [hSk1, fStep, if_pos rfl]
        unfold S
        have hnotz : ¬ k ≤ z m := by omega
        rw [if_neg hnotz]
        have hk_eq : k = C m x + 1 := by omega
        have hy : y m k = x + 1 := by
          refine y_spec m k (x + 1) hm (Or.inr ?_) ?_
          · rw [Nat.add_sub_cancel]; omega
          · rw [C_succ, hk_eq]
            have hDx1 : 1 ≤ D m (x + 1) := by
              rw [D]
              exact Nat.mul_pos (G_pos m hm) (Nat.one_le_pow _ 3 (by decide))
            omega
        rw [hy]
        have hCD : D m (x + 1) ≤ C m (x + 1) - k := by
          rw [C_succ, hk_eq]
          have hDx1 : 1 ≤ D m (x + 1) := by
            rw [D]
            exact Nat.mul_pos (G_pos m hm) (Nat.one_le_pow _ 3 (by decide))
          omega
        rw [if_pos hCD]
        have hDx1_eq : D m (x + 1) = 3 * D m x := by
          rw [D, D, Nat.add_sub_cancel]
          conv_lhs => rw [← Nat.sub_add_cancel hxpos, pow_succ']
          ring
        omega
      · have hk_le : k ≤ C m x := by omega
        have hy1 : y m (k - 1) = x := rfl
        have hy2 : y m k = x := y_spec m k x hm (Or.inr (by omega)) hk_le
        unfold S fStep
        have hnotz : ¬ k ≤ z m := by omega
        have hnotz1 : ¬ k - 1 ≤ z m := by omega
        rw [if_neg hnotz, hy2, if_neg hnotz1, hy1]
        by_cases hd1 : D m x < C m x - (k - 1)
        · have h1 : D m x ≤ C m x - k := by omega
          have h2 : D m x ≤ C m x - (k - 1) := by omega
          rw [if_pos h1, if_pos h2]
          have hne1 : D m x + 1 ≠ 1 := by omega
          have hnotle : ¬ (D m x + 1 ≤ ((m + k - 1) + 1) / 2) := by omega
          rw [if_neg hne1, if_neg hnotle]
        · by_cases hd2 : C m x - (k - 1) = D m x
          · have h1 : ¬ (D m x ≤ C m x - k) := by omega
            have h2 : D m x ≤ C m x - (k - 1) := by omega
            rw [if_neg h1, if_pos h2]
            have hne1 : D m x + 1 ≠ 1 := by omega
            have hle : D m x + 1 ≤ ((m + k - 1) + 1) / 2 := by omega
            rw [if_neg hne1, if_pos hle]
            omega
          · have h1 : ¬ (D m x ≤ C m x - k) := by omega
            have h2 : ¬ (D m x ≤ C m x - (k - 1)) := by omega
            rw [if_neg h1, if_neg h2]
            have hne1 : C m x - (k - 1) + 1 ≠ 1 := by omega
            have hle : C m x - (k - 1) + 1 ≤ ((m + k - 1) + 1) / 2 := by omega
            rw [if_neg hne1, if_pos hle]
            omega

private lemma T_eq_S (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) : T (m + k - 1) k = S m k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.add_sub_cancel, T_one m hm]
    unfold S
    have h1z : 1 ≤ z m := z_pos m hm
    rw [if_pos h1z]
    unfold z
    omega
  | succ k hk ih =>
    have h2 : 2 ≤ k + 1 := by omega
    have hkn : k + 1 ≤ m + (k + 1) - 1 := by omega
    rw [T_succ (m + (k + 1) - 1) (k + 1) h2 hkn]
    have hpred : m + (k + 1) - 1 - 1 = m + k - 1 := by omega
    have hkp : k + 1 - 1 = k := by omega
    rw [hpred, hkp, ih, S_recurrence m (k + 1) hm h2, hkp]

end OMA.OeisA330155

theorem OMA.solution : type_of% @OMA.S_oeis_a330155.main := by
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hkz
    rw [OMA.OeisA330155.T_eq_S m k hm hk]
    unfold OMA.S_oeis_a330155.S
    rw [if_pos hkz]
  · intro x
    have hCx : 1 ≤ OMA.S_oeis_a330155.C m x := by
      have h0 := OMA.OeisA330155.z_pos m hm
      have hmono := (OMA.OeisA330155.C_strictMono m hm).monotone (Nat.zero_le x)
      have hc0 : OMA.S_oeis_a330155.C m 0 = OMA.S_oeis_a330155.z m := by
        simp [OMA.S_oeis_a330155.C]
      omega
    rw [OMA.OeisA330155.T_eq_S m _ hm hCx, OMA.OeisA330155.S_C_eq m x hm]
  · intro k hk
    exact OMA.OeisA330155.T_eq_S m k hm hk
