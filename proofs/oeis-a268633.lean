import OMAStatements.S_oeis_a268633
import Mathlib

open OMA.S_oeis_a268633 PowerSeries

/-- Horizontal pair of a row. -/
def OMA.a268633_h (r : Fin 2 → Fin 3) : ℕ := if (r 0 : ℕ) + (r 1 : ℕ) = 2 then 1 else 0

/-- Vertical pairs between two consecutive rows. -/
def OMA.a268633_v (r t : Fin 2 → Fin 3) : ℕ :=
  (if (r 0 : ℕ) + (t 0 : ℕ) = 2 then 1 else 0) + (if (r 1 : ℕ) + (t 1 : ℕ) = 2 then 1 else 0)

theorem OMA.a268633_p0 (x : Fin 1 → Fin 2 → Fin 3) : pairsTotallingTwo 0 x = OMA.a268633_h (x 0) := by
  unfold pairsTotallingTwo OMA.a268633_h
  have e : (Finset.univ : Finset (Fin 0 × Fin 2)) = ∅ := Finset.univ_eq_empty
  rw [e, Finset.filter_empty, Finset.card_empty, add_zero, Finset.card_filter, Fin.sum_univ_one]

theorem OMA.a268633_pc (m : ℕ) (r : Fin 2 → Fin 3) (y : Fin (m + 1) → Fin 2 → Fin 3) :
    pairsTotallingTwo (m + 1) (Fin.cons r y : Fin (m + 2) → Fin 2 → Fin 3) =
      OMA.a268633_h r + OMA.a268633_v r (y 0) + pairsTotallingTwo m y := by
  unfold pairsTotallingTwo OMA.a268633_h OMA.a268633_v
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc, add_zero]
  simp only [Fin.succ_zero_eq_one, Finset.sum_add_distrib]
  ring

/-- Arrays with `n + 1` rows, first row `s`, and exactly `c` pairs. -/
def OMA.a268633_N : ℕ → (Fin 2 → Fin 3) → ℕ → ℕ
  | 0, s, c => if OMA.a268633_h s = c then 1 else 0
  | n + 1, s, c => ∑ t : Fin 2 → Fin 3,
      if OMA.a268633_h s + OMA.a268633_v s t ≤ c then
        OMA.a268633_N n t (c - (OMA.a268633_h s + OMA.a268633_v s t)) else 0

theorem OMA.a268633_V (n : ℕ) : ∀ (s : Fin 2 → Fin 3) (c : ℕ),
    (∑ x : Fin (n + 1) → Fin 2 → Fin 3,
      (if x 0 = s ∧ pairsTotallingTwo n x = c then 1 else 0)) = OMA.a268633_N n s c := by
  induction n with
  | zero =>
    intro s c
    rw [OMA.a268633_N]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2 → Fin 3))
      (fun x : Fin 1 → Fin 2 → Fin 3 => if x 0 = s ∧ pairsTotallingTwo 0 x = c then 1 else 0)
      (fun r => if r = s ∧ OMA.a268633_h r = c then 1 else 0)
      (fun x => by rw [OMA.a268633_p0]; rfl)]
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hr h1
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro s c
    rw [OMA.a268633_N]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => Fin 2 → Fin 3))
      (fun p => if p.1 = s ∧
        OMA.a268633_h p.1 + OMA.a268633_v p.1 (p.2 0) + pairsTotallingTwo n p.2 = c then 1 else 0)
      (fun x => if x 0 = s ∧ pairsTotallingTwo (n + 1) x = c then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 2) → Fin 2 → Fin 3) 0 = s ∧
          pairsTotallingTwo (n + 1) (Fin.cons p.1 p.2 : Fin (n + 2) → Fin 2 → Fin 3) = c then 1 else 0)
        rw [OMA.a268633_pc, Fin.cons_zero])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · have h2 : ∀ t : Fin 2 → Fin 3,
          (if OMA.a268633_h s + OMA.a268633_v s t ≤ c then
            OMA.a268633_N n t (c - (OMA.a268633_h s + OMA.a268633_v s t)) else 0) =
          ∑ y : Fin (n + 1) → Fin 2 → Fin 3,
            (if y 0 = t ∧ OMA.a268633_h s + OMA.a268633_v s t + pairsTotallingTwo n y = c
              then 1 else 0) := by
        intro t
        by_cases hb : OMA.a268633_h s + OMA.a268633_v s t ≤ c
        · rw [if_pos hb, ← ih t]
          apply Finset.sum_congr rfl
          intro y _
          apply if_congr _ rfl rfl
          constructor
          · rintro ⟨h3, h4⟩; exact ⟨h3, by omega⟩
          · rintro ⟨h3, h4⟩; exact ⟨h3, by omega⟩
        · rw [if_neg hb]
          symm
          apply Finset.sum_eq_zero
          intro y _
          rw [if_neg]
          rintro ⟨-, h3⟩
          omega
      rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (y 0)]
      · apply if_congr _ rfl rfl
        constructor
        · rintro ⟨-, h3⟩; exact ⟨rfl, h3⟩
        · rintro ⟨-, h3⟩; exact ⟨rfl, h3⟩
      · intro t _ ht
        rw [if_neg]
        rintro ⟨h3, -⟩
        exact ht h3.symm
      · intro h3
        exact absurd (Finset.mem_univ _) h3
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      rintro ⟨h3, -⟩
      exact hr h3
    · intro h3
      exact absurd (Finset.mem_univ _) h3

theorem OMA.a268633_a (m : ℕ) : a (m + 1) = ∑ s : Fin 2 → Fin 3, OMA.a268633_N m s 1 := by
  rw [a, Finset.card_filter, Finset.sum_congr rfl (fun s _ => (OMA.a268633_V m s 1).symm),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x 0)]
  · apply if_congr _ rfl rfl
    constructor
    · intro h; exact ⟨rfl, h⟩
    · intro h; exact h.2
  · intro t _ ht
    rw [if_neg]
    rintro ⟨h3, -⟩
    exact ht h3.symm
  · intro h3
    exact absurd (Finset.mem_univ _) h3

theorem OMA.a268633_sum (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ t, f t = ∑ a : Fin 3, ∑ b : Fin 3, f ![a, b] := by
  rw [Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 3)) f (fun p => f ![p.1, p.2])
    (fun t => by
      congr 1
      funext i
      fin_cases i <;> rfl), Fintype.sum_prod_type]

def OMA.a268633_w : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * 3 ^ n

def OMA.a268633_u : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * OMA.a268633_u n + OMA.a268633_w n + 2 * 3 ^ n

theorem OMA.a268633_hh (a b : Fin 3) :
    OMA.a268633_h ![a, b] = if (a : ℕ) + (b : ℕ) = 2 then 1 else 0 := rfl

theorem OMA.a268633_vv (a b a' b' : Fin 3) :
    OMA.a268633_v ![a, b] ![a', b'] =
      (if (a : ℕ) + (a' : ℕ) = 2 then 1 else 0) + (if (b : ℕ) + (b' : ℕ) = 2 then 1 else 0) := rfl

set_option maxHeartbeats 4000000 in
theorem OMA.a268633_cls (n : ℕ) : ∀ a b : Fin 3,
    OMA.a268633_N n ![a, b] 0 = (if (a : ℕ) + (b : ℕ) = 2 then 0 else 3 ^ n) ∧
    OMA.a268633_N n ![a, b] 1 =
      (if (a : ℕ) + (b : ℕ) = 2 then OMA.a268633_w n else OMA.a268633_u n) := by
  induction n with
  | zero =>
    intro a b
    rw [OMA.a268633_N, OMA.a268633_N, OMA.a268633_hh]
    fin_cases a <;> fin_cases b <;> simp [OMA.a268633_w, OMA.a268633_u]
  | succ n ih =>
    intro a b
    have i0 : ∀ a b : Fin 3, OMA.a268633_N n ![a, b] 0 =
        (if (a : ℕ) + (b : ℕ) = 2 then 0 else 3 ^ n) := fun a b => (ih a b).1
    have i1 : ∀ a b : Fin 3, OMA.a268633_N n ![a, b] 1 =
        (if (a : ℕ) + (b : ℕ) = 2 then OMA.a268633_w n else OMA.a268633_u n) := fun a b => (ih a b).2
    rw [OMA.a268633_N, OMA.a268633_N, OMA.a268633_sum, OMA.a268633_sum, OMA.a268633_u,
      show OMA.a268633_w (n + 1) = 2 * 3 ^ n from rfl]
    simp only [OMA.a268633_hh, OMA.a268633_vv, Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [i0] <;> ring
    · fin_cases a <;> fin_cases b <;> simp [i0, i1] <;> ring

theorem OMA.a268633_val (m : ℕ) : a (m + 1) = 6 * OMA.a268633_u m + 3 * OMA.a268633_w m := by
  rw [OMA.a268633_a, OMA.a268633_sum]
  simp only [Fin.sum_univ_three, (OMA.a268633_cls m _ _).2]
  simp
  ring

theorem OMA.a268633_u3 (k : ℕ) : 3 * OMA.a268633_u (k + 1) = 3 ^ k * (8 * k + 9) := by
  induction k with
  | zero => simp [OMA.a268633_u, OMA.a268633_w]
  | succ k ih =>
    rw [OMA.a268633_u, OMA.a268633_w]
    have e : 3 * (3 * OMA.a268633_u (k + 1) + 2 * 3 ^ k + 2 * 3 ^ (k + 1)) =
        3 * (3 * OMA.a268633_u (k + 1)) + 6 * 3 ^ k + 6 * 3 ^ (k + 1) := by ring
    rw [e, ih]
    ring

theorem OMA.a268633_cf (k : ℕ) : a (k + 2) = 8 * 3 ^ k * (2 * k + 3) := by
  rw [OMA.a268633_val, OMA.a268633_w]
  have h := OMA.a268633_u3 k
  have e : 6 * OMA.a268633_u (k + 1) + 3 * (2 * 3 ^ k) = 2 * (3 * OMA.a268633_u (k + 1)) + 6 * 3 ^ k := by
    ring
  rw [e, h]
  ring

theorem OMA.a268633_rec (m : ℕ) : (a (m + 4) : ℤ) = 6 * a (m + 3) - 9 * a (m + 2) := by
  rw [show m + 4 = (m + 2) + 2 by ring, show m + 3 = (m + 1) + 2 by ring, OMA.a268633_cf,
    OMA.a268633_cf, OMA.a268633_cf]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268633.main := by
  have v0 : a 0 = 0 := rfl
  have v1 : a 1 = 3 := by
    rw [OMA.a268633_val]; rfl
  have v2 : a 2 = 24 := by
    rw [OMA.a268633_cf]; norm_num
  have v3 : a 3 = 120 := by
    rw [OMA.a268633_cf]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simpa using OMA.a268633_rec m
  · have h3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have h6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
    have h9 : (9 : ℚ⟦X⟧) = C (9 : ℚ) := (map_ofNat C 9).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X) ^ 2 =
        PowerSeries.mk (fun n => (a n : ℚ)) - (6 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
          + (9 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) := by ring
    have e2 : (3 * X * (1 + X) ^ 2 : ℚ⟦X⟧) =
        (3 : ℚ⟦X⟧) * (1 * X ^ 1) + (6 : ℚ⟦X⟧) * (1 * X ^ 2) + (3 : ℚ⟦X⟧) * (1 * X ^ 3) := by ring
    rw [e1, e2, h3, h6, h9]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0]
    | 1 => simp [v0, v1]
    | 2 => simp [v0, v1, v2]; norm_num
    | 3 => simp [v1, v2, v3]; norm_num
    | (m + 4) =>
      have h := OMA.a268633_rec m
      have hq : (a (m + 4) : ℚ) = 6 * a (m + 3) - 9 * a (m + 2) := by exact_mod_cast h
      have s1 : m + 4 - 1 = m + 3 := by omega
      have s2 : m + 4 - 2 = m + 2 := by omega
      have c1 : (1 : ℕ) ≤ m + 4 := by omega
      have c2 : (2 : ℕ) ≤ m + 4 := by omega
      have c3 : (3 : ℕ) ≤ m + 4 := by omega
      have t1 : ¬ (m + 3 = 0) := by omega
      have t2 : ¬ (m + 2 = 0) := by omega
      have t3 : ¬ (m + 4 - 3 = 0) := by omega
      simp only [s1, s2, c1, c2, c3, if_true, t1, t2, t3, if_false]
      rw [hq]; ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [OMA.a268633_cf]
    have e1 : k + 2 - 2 = k := by omega
    have e2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rw [e1, e2]
