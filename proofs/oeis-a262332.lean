import OMAStatements.S_oeis_a262332
import Mathlib

namespace OMA.P_oeis_a262332
open OMA.S_oeis_a262332 Finset

def cs {m w : ℕ} (A : Fin m → Fin w → Bool) (j : Fin w) : ℕ :=
  ∑ i : Fin m, if A i j then 2 ^ (m - 1 - i.val) else 0

def Hc (k m : ℕ) (d : Fin (k + 1) → ℕ) : ℕ :=
  (univ.filter (fun A : Fin m → Fin (k + 1) → Bool =>
    (∀ i, rowVal k (A i) % 3 = 0) ∧ ∀ j, (d j * 2 ^ m + cs A j) % 3 = 0)).card

theorem cs_cons {m w : ℕ} (r : Fin w → Bool) (A : Fin m → Fin w → Bool) (j : Fin w) :
    cs (Fin.cons r A : Fin (m + 1) → Fin w → Bool) j = (if r j then 2 ^ m else 0) + cs A j := by
  unfold cs
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · congr 1; omega
  · rfl

theorem Hc_succ (k m : ℕ) (d : Fin (k + 1) → ℕ) :
    Hc k (m + 1) d = ∑ r : Fin (k + 1) → Bool,
      if rowVal k r % 3 = 0 then Hc k m (fun j => 2 * d j + if r j then 1 else 0) else 0 := by
  unfold Hc
  rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (k + 1) → Bool)).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.card_filter]
  have key : ∀ A : Fin m → Fin (k + 1) → Bool,
      ((∀ i, rowVal k ((Fin.consEquiv (fun _ : Fin (m + 1) => Fin (k + 1) → Bool)) (r, A) i) % 3 = 0) ∧
        ∀ j, (d j * 2 ^ (m + 1) + cs ((Fin.consEquiv (fun _ : Fin (m + 1) => Fin (k + 1) → Bool)) (r, A)) j) % 3 = 0) ↔
      rowVal k r % 3 = 0 ∧ ((∀ i, rowVal k (A i) % 3 = 0) ∧
        ∀ j, ((2 * d j + if r j then 1 else 0) * 2 ^ m + cs A j) % 3 = 0) := by
    intro A
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      cs_cons]
    have e : ∀ j, d j * 2 ^ (m + 1) + ((if r j then 2 ^ m else 0) + cs A j) =
        (2 * d j + if r j then 1 else 0) * 2 ^ m + cs A j := by
      intro j; split_ifs <;> ring
    simp only [e]
    tauto
  split_ifs with hr
  · apply Finset.sum_congr rfl
    intro A _
    rw [if_congr (key A) rfl rfl]
    simp only [hr, true_and]
  · apply Finset.sum_eq_zero
    intro A _
    rw [if_congr (key A) rfl rfl]
    simp [hr]

theorem Hc_mod (k m : ℕ) (d d' : Fin (k + 1) → ℕ) (h : ∀ j, d j % 3 = d' j % 3) :
    Hc k m d = Hc k m d' := by
  unfold Hc
  congr 1
  apply Finset.filter_congr
  intro A _
  have e : ∀ j, (d j * 2 ^ m + cs A j) % 3 = (d' j * 2 ^ m + cs A j) % 3 := by
    intro j
    rw [Nat.add_mod, Nat.mul_mod, h j, ← Nat.mul_mod, ← Nat.add_mod]
  simp only [e]

theorem Hc_zero (k : ℕ) (d : Fin (k + 1) → ℕ) :
    Hc k 0 d = if ∀ j, d j % 3 = 0 then 1 else 0 := by
  unfold Hc
  simp only [cs, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, mul_one,
    IsEmpty.forall_iff, true_and]
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h)]; rfl
  · rw [Finset.filter_false_of_mem (fun _ _ => h)]; rfl

theorem T_eq (n k : ℕ) : T n k = Hc k (n + 1) (fun _ => 0) := by
  unfold T Hc
  congr 1
  apply Finset.filter_congr
  intro A _
  simp only [zero_mul, zero_add, colVal, cs, show n + 1 - 1 = n by omega]

end OMA.P_oeis_a262332

namespace OMA.P_oeis_a262332
open OMA.S_oeis_a262332 Finset

def RL1 : List (Fin 2 → Bool) := [![false, false], ![true, true]]

theorem filt1 : (univ.filter (fun r : Fin 2 → Bool => rowVal 1 r % 3 = 0)) = RL1.toFinset := by
  decide

theorem nodup1 : RL1.Nodup := by decide

def dec1 (c : ℕ) : Fin 2 → ℕ := fun j => c / 3 ^ j.val % 3

def enc1 (c : ℕ) (r : Fin 2 → Bool) : ℕ :=
  ∑ j : Fin 2, ((2 * (c / 3 ^ j.val % 3) + if r j then 1 else 0) % 3) * 3 ^ j.val

theorem enc_lt1 (c : ℕ) (r : Fin 2 → Bool) : enc1 c r < 9 := by
  unfold enc1
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  norm_num
  omega

theorem dec_enc1 (c : ℕ) (r : Fin 2 → Bool) (j : Fin 2) :
    dec1 (enc1 c r) j % 3 = (2 * dec1 c j + if r j then 1 else 0) % 3 := by
  unfold dec1 enc1
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp <;> omega

def F1 (m c : ℕ) : ℕ := Hc 1 m (dec1 c)

theorem F_succ1 (m c : ℕ) :
    (F1 (m + 1) c : ℤ) = (RL1.map (fun r => (F1 m (enc1 c r) : ℤ))).sum := by
  unfold F1
  rw [Hc_succ, ← Finset.sum_filter, filt1, List.sum_toFinset _ nodup1]
  push_cast
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Nat.cast_inj]
  apply Hc_mod
  intro j
  rw [dec_enc1]

theorem F_zero1 (c : ℕ) (hc : c < 9) : (F1 0 c : ℤ) = if c = 0 then 1 else 0 := by
  unfold F1
  rw [Hc_zero]
  have e : (∀ j, dec1 c j % 3 = 0) ↔ c = 0 := by
    constructor
    · intro h; have h0 := h 0; have h1 := h 1; simp only [dec1] at *; norm_num at *; omega
    · rintro rfl j; simp [dec1]
  by_cases h : c = 0
  · rw [if_pos (e.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h2 => h (e.mp h2)), if_neg h]; rfl

def tb1 : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 1, 0, 0, 0, 0]
  | 2 => [2, 0, 0, 0, 1, 0, 0, 0, 1]
  | 3 => [3, 0, 0, 0, 3, 0, 0, 0, 2]
  | _ => [6, 0, 0, 0, 5, 0, 0, 0, 5]

theorem tb_step1 : ∀ m < 4, ∀ c < 9, (tb1 (m + 1)).getD c 0 =
    (RL1.map (fun r => (tb1 m).getD (enc1 c r) 0)).sum := by
  decide +kernel

theorem tb_zero1 : ∀ c < 9, (tb1 0).getD c 0 = if c = 0 then 1 else 0 := by
  decide +kernel

theorem tb_rec1 : ∀ c < 9, (tb1 4).getD c 0 =
    2 * (tb1 3).getD c 0 + 1 * (tb1 2).getD c 0 + (-2) * (tb1 1).getD c 0 := by
  decide +kernel

theorem F_tb1 : ∀ m, m ≤ 4 → ∀ c < 9, (F1 m c : ℤ) = (tb1 m).getD c 0 := by
  intro m
  induction m with
  | zero => intro _ c hc; rw [F_zero1 c hc, tb_zero1 c hc]
  | succ m ih =>
    intro hm c hc
    rw [F_succ1, tb_step1 m (by omega) c hc]
    congr 1
    apply List.map_congr_left
    intro r _
    exact ih (by omega) _ (enc_lt1 c r)

theorem F_rec1 (m : ℕ) : ∀ c < 9, (F1 (m + 4) c : ℤ) =
    2 * F1 (m + 3) c + 1 * F1 (m + 2) c + (-2) * F1 (m + 1) c := by
  induction m with
  | zero =>
    intro c hc
    rw [F_tb1 4 le_rfl c hc, F_tb1 3 (by norm_num) c hc, F_tb1 2 (by norm_num) c hc,
      F_tb1 1 (by norm_num) c hc]
    exact tb_rec1 c hc
  | succ m ih =>
    intro c hc
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega,
      show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
      F_succ1 (m + 4), F_succ1 (m + 3), F_succ1 (m + 2), F_succ1 (m + 1)]
    have h := fun r => ih (enc1 c r) (enc_lt1 c r)
    simp only [RL1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
    ring

theorem T_F1 (n : ℕ) : (T n 1 : ℤ) = F1 (n + 1) 0 := by
  rw [T_eq, F1]
  congr 2
  funext j
  simp [dec1]

def RL2 : List (Fin 3 → Bool) := [![false, false, false], ![false, true, true], ![true, true, false]]

theorem filt2 : (univ.filter (fun r : Fin 3 → Bool => rowVal 2 r % 3 = 0)) = RL2.toFinset := by
  decide

theorem nodup2 : RL2.Nodup := by decide

def dec2 (c : ℕ) : Fin 3 → ℕ := fun j => c / 3 ^ j.val % 3

def enc2 (c : ℕ) (r : Fin 3 → Bool) : ℕ :=
  ∑ j : Fin 3, ((2 * (c / 3 ^ j.val % 3) + if r j then 1 else 0) % 3) * 3 ^ j.val

theorem enc_lt2 (c : ℕ) (r : Fin 3 → Bool) : enc2 c r < 27 := by
  unfold enc2
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  norm_num
  omega

theorem dec_enc2 (c : ℕ) (r : Fin 3 → Bool) (j : Fin 3) :
    dec2 (enc2 c r) j % 3 = (2 * dec2 c j + if r j then 1 else 0) % 3 := by
  unfold dec2 enc2
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp <;> omega

def F2 (m c : ℕ) : ℕ := Hc 2 m (dec2 c)

theorem F_succ2 (m c : ℕ) :
    (F2 (m + 1) c : ℤ) = (RL2.map (fun r => (F2 m (enc2 c r) : ℤ))).sum := by
  unfold F2
  rw [Hc_succ, ← Finset.sum_filter, filt2, List.sum_toFinset _ nodup2]
  push_cast
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Nat.cast_inj]
  apply Hc_mod
  intro j
  rw [dec_enc2]

theorem F_zero2 (c : ℕ) (hc : c < 27) : (F2 0 c : ℤ) = if c = 0 then 1 else 0 := by
  unfold F2
  rw [Hc_zero]
  have e : (∀ j, dec2 c j % 3 = 0) ↔ c = 0 := by
    constructor
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; simp only [dec2] at *; norm_num at *; omega
    · rintro rfl j; simp [dec2]
  by_cases h : c = 0
  · rw [if_pos (e.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h2 => h (e.mp h2)), if_neg h]; rfl

def tb2 : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
  | 3 => [5, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 2, 5, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0]
  | _ => [15, 0, 0, 0, 9, 0, 0, 0, 9, 0, 0, 9, 9, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0, 6, 9, 0, 0]

theorem tb_step2 : ∀ m < 4, ∀ c < 27, (tb2 (m + 1)).getD c 0 =
    (RL2.map (fun r => (tb2 m).getD (enc2 c r) 0)).sum := by
  decide +kernel

theorem tb_zero2 : ∀ c < 27, (tb2 0).getD c 0 = if c = 0 then 1 else 0 := by
  decide +kernel

theorem tb_rec2 : ∀ c < 27, (tb2 4).getD c 0 =
    3 * (tb2 3).getD c 0 + 3 * (tb2 2).getD c 0 + (-9) * (tb2 1).getD c 0 := by
  decide +kernel

theorem F_tb2 : ∀ m, m ≤ 4 → ∀ c < 27, (F2 m c : ℤ) = (tb2 m).getD c 0 := by
  intro m
  induction m with
  | zero => intro _ c hc; rw [F_zero2 c hc, tb_zero2 c hc]
  | succ m ih =>
    intro hm c hc
    rw [F_succ2, tb_step2 m (by omega) c hc]
    congr 1
    apply List.map_congr_left
    intro r _
    exact ih (by omega) _ (enc_lt2 c r)

theorem F_rec2 (m : ℕ) : ∀ c < 27, (F2 (m + 4) c : ℤ) =
    3 * F2 (m + 3) c + 3 * F2 (m + 2) c + (-9) * F2 (m + 1) c := by
  induction m with
  | zero =>
    intro c hc
    rw [F_tb2 4 le_rfl c hc, F_tb2 3 (by norm_num) c hc, F_tb2 2 (by norm_num) c hc,
      F_tb2 1 (by norm_num) c hc]
    exact tb_rec2 c hc
  | succ m ih =>
    intro c hc
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega,
      show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
      F_succ2 (m + 4), F_succ2 (m + 3), F_succ2 (m + 2), F_succ2 (m + 1)]
    have h := fun r => ih (enc2 c r) (enc_lt2 c r)
    simp only [RL2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
    ring

theorem T_F2 (n : ℕ) : (T n 2 : ℤ) = F2 (n + 1) 0 := by
  rw [T_eq, F2]
  congr 2
  funext j
  simp [dec2]

def RL3 : List (Fin 4 → Bool) := [![false, false, false, false], ![false, false, true, true], ![false, true, true, false], ![true, false, false, true], ![true, true, false, false], ![true, true, true, true]]

theorem filt3 : (univ.filter (fun r : Fin 4 → Bool => rowVal 3 r % 3 = 0)) = RL3.toFinset := by
  decide

theorem nodup3 : RL3.Nodup := by decide

def dec3 (c : ℕ) : Fin 4 → ℕ := fun j => c / 3 ^ j.val % 3

def enc3 (c : ℕ) (r : Fin 4 → Bool) : ℕ :=
  ∑ j : Fin 4, ((2 * (c / 3 ^ j.val % 3) + if r j then 1 else 0) % 3) * 3 ^ j.val

theorem enc_lt3 (c : ℕ) (r : Fin 4 → Bool) : enc3 c r < 81 := by
  unfold enc3
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  norm_num
  omega

theorem dec_enc3 (c : ℕ) (r : Fin 4 → Bool) (j : Fin 4) :
    dec3 (enc3 c r) j % 3 = (2 * dec3 c j + if r j then 1 else 0) % 3 := by
  unfold dec3 enc3
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp <;> omega

def F3 (m c : ℕ) : ℕ := Hc 3 m (dec3 c)

theorem F_succ3 (m c : ℕ) :
    (F3 (m + 1) c : ℤ) = (RL3.map (fun r => (F3 m (enc3 c r) : ℤ))).sum := by
  unfold F3
  rw [Hc_succ, ← Finset.sum_filter, filt3, List.sum_toFinset _ nodup3]
  push_cast
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Nat.cast_inj]
  apply Hc_mod
  intro j
  rw [dec_enc3]

theorem F_zero3 (c : ℕ) (hc : c < 81) : (F3 0 c : ℤ) = if c = 0 then 1 else 0 := by
  unfold F3
  rw [Hc_zero]
  have e : (∀ j, dec3 c j % 3 = 0) ↔ c = 0 := by
    constructor
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; simp only [dec3] at *; norm_num at *; omega
    · rintro rfl j; simp [dec3]
  by_cases h : c = 0
  · rw [if_pos (e.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h2 => h (e.mp h2)), if_neg h]; rfl

def tb3 : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [6, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1]
  | 3 => [15, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 6, 15, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 6, 0, 0, 0, 15, 0, 0, 0, 6, 6, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 6, 6, 0, 0, 0, 6, 0, 0, 0, 6, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 6, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 6]
  | _ => [90, 0, 0, 0, 54, 0, 0, 0, 54, 0, 0, 54, 54, 0, 0, 0, 36, 0, 0, 54, 0, 0, 0, 36, 54, 0, 0, 0, 54, 0, 0, 0, 36, 54, 0, 0, 54, 0, 0, 0, 45, 0, 0, 0, 45, 0, 0, 36, 36, 0, 0, 0, 45, 0, 0, 0, 54, 54, 0, 0, 0, 36, 0, 0, 36, 0, 0, 0, 45, 36, 0, 0, 54, 0, 0, 0, 45, 0, 0, 0, 45]

theorem tb_step3 : ∀ m < 4, ∀ c < 81, (tb3 (m + 1)).getD c 0 =
    (RL3.map (fun r => (tb3 m).getD (enc3 c r) 0)).sum := by
  decide +kernel

theorem tb_zero3 : ∀ c < 81, (tb3 0).getD c 0 = if c = 0 then 1 else 0 := by
  decide +kernel

theorem tb_rec3 : ∀ c < 81, (tb3 4).getD c 0 =
    6 * (tb3 3).getD c 0 + 9 * (tb3 2).getD c 0 + (-54) * (tb3 1).getD c 0 := by
  decide +kernel

theorem F_tb3 : ∀ m, m ≤ 4 → ∀ c < 81, (F3 m c : ℤ) = (tb3 m).getD c 0 := by
  intro m
  induction m with
  | zero => intro _ c hc; rw [F_zero3 c hc, tb_zero3 c hc]
  | succ m ih =>
    intro hm c hc
    rw [F_succ3, tb_step3 m (by omega) c hc]
    congr 1
    apply List.map_congr_left
    intro r _
    exact ih (by omega) _ (enc_lt3 c r)

theorem F_rec3 (m : ℕ) : ∀ c < 81, (F3 (m + 4) c : ℤ) =
    6 * F3 (m + 3) c + 9 * F3 (m + 2) c + (-54) * F3 (m + 1) c := by
  induction m with
  | zero =>
    intro c hc
    rw [F_tb3 4 le_rfl c hc, F_tb3 3 (by norm_num) c hc, F_tb3 2 (by norm_num) c hc,
      F_tb3 1 (by norm_num) c hc]
    exact tb_rec3 c hc
  | succ m ih =>
    intro c hc
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega,
      show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
      F_succ3 (m + 4), F_succ3 (m + 3), F_succ3 (m + 2), F_succ3 (m + 1)]
    have h := fun r => ih (enc3 c r) (enc_lt3 c r)
    simp only [RL3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
    ring

theorem T_F3 (n : ℕ) : (T n 3 : ℤ) = F3 (n + 1) 0 := by
  rw [T_eq, F3]
  congr 2
  funext j
  simp [dec3]

end OMA.P_oeis_a262332

open OMA.P_oeis_a262332 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262332.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
  simp only [T_F1, T_F2, T_F3]
  refine ⟨?_, ?_, ?_⟩
  · have := F_rec1 (m + 1) 0 (by norm_num)
    rw [show m + 1 + 4 = m + 4 + 1 by omega, show m + 1 + 3 = m + 3 + 1 by omega,
      show m + 1 + 2 = m + 2 + 1 by omega, show m + 1 + 1 = m + 1 + 1 by omega] at this
    linarith
  · have := F_rec2 (m + 1) 0 (by norm_num)
    rw [show m + 1 + 4 = m + 4 + 1 by omega, show m + 1 + 3 = m + 3 + 1 by omega,
      show m + 1 + 2 = m + 2 + 1 by omega, show m + 1 + 1 = m + 1 + 1 by omega] at this
    linarith
  · have := F_rec3 (m + 1) 0 (by norm_num)
    rw [show m + 1 + 4 = m + 4 + 1 by omega, show m + 1 + 3 = m + 3 + 1 by omega,
      show m + 1 + 2 = m + 2 + 1 by omega, show m + 1 + 1 = m + 1 + 1 by omega] at this
    linarith
