import OMAStatements.S_oeis_a270112
import Mathlib

open OMA.S_oeis_a270112 PowerSeries

/-- Horizontal pair of a row. -/
def OMA.a270112_h (r : Fin 2 → Fin 8) : ℕ := if (r 0 : ℕ) + (r 1 : ℕ) = 7 then 1 else 0

/-- Vertical pairs between two consecutive rows. -/
def OMA.a270112_v (r t : Fin 2 → Fin 8) : ℕ :=
  (if (r 0 : ℕ) + (t 0 : ℕ) = 7 then 1 else 0) + (if (r 1 : ℕ) + (t 1 : ℕ) = 7 then 1 else 0)

theorem OMA.a270112_p0 (x : Fin 1 → Fin 2 → Fin 8) : pairsTotallingSeven 0 x = OMA.a270112_h (x 0) := by
  unfold pairsTotallingSeven OMA.a270112_h
  have e : (Finset.univ : Finset (Fin 0 × Fin 2)) = ∅ := Finset.univ_eq_empty
  rw [e, Finset.filter_empty, Finset.card_empty, add_zero, Finset.card_filter, Fin.sum_univ_one]

theorem OMA.a270112_pc (m : ℕ) (r : Fin 2 → Fin 8) (y : Fin (m + 1) → Fin 2 → Fin 8) :
    pairsTotallingSeven (m + 1) (Fin.cons r y : Fin (m + 2) → Fin 2 → Fin 8) =
      OMA.a270112_h r + OMA.a270112_v r (y 0) + pairsTotallingSeven m y := by
  unfold pairsTotallingSeven OMA.a270112_h OMA.a270112_v
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc, add_zero]
  simp only [Fin.succ_zero_eq_one, Finset.sum_add_distrib]
  ring

/-- Arrays with `n + 1` rows, first row `s`, and exactly `c` pairs. -/
def OMA.a270112_N : ℕ → (Fin 2 → Fin 8) → ℕ → ℕ
  | 0, s, c => if OMA.a270112_h s = c then 1 else 0
  | n + 1, s, c => ∑ t : Fin 2 → Fin 8,
      if OMA.a270112_h s + OMA.a270112_v s t ≤ c then
        OMA.a270112_N n t (c - (OMA.a270112_h s + OMA.a270112_v s t)) else 0

theorem OMA.a270112_V (n : ℕ) : ∀ (s : Fin 2 → Fin 8) (c : ℕ),
    (∑ x : Fin (n + 1) → Fin 2 → Fin 8,
      (if x 0 = s ∧ pairsTotallingSeven n x = c then 1 else 0)) = OMA.a270112_N n s c := by
  induction n with
  | zero =>
    intro s c
    rw [OMA.a270112_N]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2 → Fin 8))
      (fun x : Fin 1 → Fin 2 → Fin 8 => if x 0 = s ∧ pairsTotallingSeven 0 x = c then 1 else 0)
      (fun r => if r = s ∧ OMA.a270112_h r = c then 1 else 0)
      (fun x => by rw [OMA.a270112_p0]; rfl)]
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
    rw [OMA.a270112_N]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => Fin 2 → Fin 8))
      (fun p => if p.1 = s ∧
        OMA.a270112_h p.1 + OMA.a270112_v p.1 (p.2 0) + pairsTotallingSeven n p.2 = c then 1 else 0)
      (fun x => if x 0 = s ∧ pairsTotallingSeven (n + 1) x = c then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 2) → Fin 2 → Fin 8) 0 = s ∧
          pairsTotallingSeven (n + 1) (Fin.cons p.1 p.2 : Fin (n + 2) → Fin 2 → Fin 8) = c then 1 else 0)
        rw [OMA.a270112_pc, Fin.cons_zero])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · have h2 : ∀ t : Fin 2 → Fin 8,
          (if OMA.a270112_h s + OMA.a270112_v s t ≤ c then
            OMA.a270112_N n t (c - (OMA.a270112_h s + OMA.a270112_v s t)) else 0) =
          ∑ y : Fin (n + 1) → Fin 2 → Fin 8,
            (if y 0 = t ∧ OMA.a270112_h s + OMA.a270112_v s t + pairsTotallingSeven n y = c
              then 1 else 0) := by
        intro t
        by_cases hb : OMA.a270112_h s + OMA.a270112_v s t ≤ c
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

theorem OMA.a270112_a (m : ℕ) : a (m + 1) = ∑ s : Fin 2 → Fin 8, OMA.a270112_N m s 1 := by
  rw [a, Finset.card_filter, Finset.sum_congr rfl (fun s _ => (OMA.a270112_V m s 1).symm),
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

theorem OMA.a270112_sum (f : (Fin 2 → Fin 8) → ℕ) :
    ∑ t, f t = ∑ a : Fin 8, ∑ b : Fin 8, f ![a, b] := by
  rw [Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 8)) f (fun p => f ![p.1, p.2])
    (fun t => by
      congr 1
      funext i
      fin_cases i <;> rfl), Fintype.sum_prod_type]

def OMA.a270112_w : ℕ → ℕ
  | 0 => 1
  | n + 1 => 42 * 43 ^ n

def OMA.a270112_u : ℕ → ℕ
  | 0 => 0
  | n + 1 => 43 * OMA.a270112_u n + 6 * OMA.a270112_w n + 12 * 43 ^ n

theorem OMA.a270112_hh (a b : Fin 8) :
    OMA.a270112_h ![a, b] = if (a : ℕ) + (b : ℕ) = 7 then 1 else 0 := rfl

theorem OMA.a270112_vv (a b a' b' : Fin 8) :
    OMA.a270112_v ![a, b] ![a', b'] =
      (if (a : ℕ) + (a' : ℕ) = 7 then 1 else 0) + (if (b : ℕ) + (b' : ℕ) = 7 then 1 else 0) := rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.a270112_cls (n : ℕ) : ∀ a b : Fin 8,
    OMA.a270112_N n ![a, b] 0 = (if (a : ℕ) + (b : ℕ) = 7 then 0 else 43 ^ n) ∧
    OMA.a270112_N n ![a, b] 1 =
      (if (a : ℕ) + (b : ℕ) = 7 then OMA.a270112_w n else OMA.a270112_u n) := by
  induction n with
  | zero =>
    intro a b
    rw [OMA.a270112_N, OMA.a270112_N, OMA.a270112_hh]
    fin_cases a <;> fin_cases b <;> simp [OMA.a270112_w, OMA.a270112_u]
  | succ n ih =>
    intro a b
    have i0 : ∀ a b : Fin 8, OMA.a270112_N n ![a, b] 0 =
        (if (a : ℕ) + (b : ℕ) = 7 then 0 else 43 ^ n) := fun a b => (ih a b).1
    have i1 : ∀ a b : Fin 8, OMA.a270112_N n ![a, b] 1 =
        (if (a : ℕ) + (b : ℕ) = 7 then OMA.a270112_w n else OMA.a270112_u n) := fun a b => (ih a b).2
    rw [OMA.a270112_N, OMA.a270112_N, OMA.a270112_sum, OMA.a270112_sum, OMA.a270112_u,
      show OMA.a270112_w (n + 1) = 42 * 43 ^ n from rfl]
    simp only [OMA.a270112_hh, OMA.a270112_vv, Fin.sum_univ_eight]
    refine ⟨?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [i0] <;> ring
    · fin_cases a <;> fin_cases b <;> simp [i0, i1] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.a270112_val (m : ℕ) : a (m + 1) = 56 * OMA.a270112_u m + 8 * OMA.a270112_w m := by
  rw [OMA.a270112_a, OMA.a270112_sum]
  simp only [Fin.sum_univ_eight, (OMA.a270112_cls m _ _).2]
  simp
  ring

theorem OMA.a270112_u3 (k : ℕ) : 43 * OMA.a270112_u (k + 1) = 43 ^ k * (768 * k + 774) := by
  induction k with
  | zero => simp [OMA.a270112_u, OMA.a270112_w]
  | succ k ih =>
    rw [OMA.a270112_u, OMA.a270112_w]
    have e : 43 * (43 * OMA.a270112_u (k + 1) + 6 * (42 * 43 ^ k) + 12 * 43 ^ (k + 1)) =
        43 * (43 * OMA.a270112_u (k + 1)) + 258 * (42 * 43 ^ k) + 516 * 43 ^ (k + 1) := by ring
    rw [e, ih]
    ring

theorem OMA.a270112_cf (k : ℕ) : 43 * a (k + 2) = 1344 * 43 ^ k * (32 * k + 43) := by
  rw [OMA.a270112_val, OMA.a270112_w]
  have h := OMA.a270112_u3 k
  have e : 43 * (56 * OMA.a270112_u (k + 1) + 8 * (42 * 43 ^ k)) =
      56 * (43 * OMA.a270112_u (k + 1)) + 14448 * 43 ^ k := by ring
  rw [e, h]
  ring

theorem OMA.a270112_rec (m : ℕ) : (a (m + 4) : ℤ) = 86 * a (m + 3) - 1849 * a (m + 2) := by
  have h4 : (43 : ℤ) * a (m + 4) = 1344 * 43 ^ (m + 2) * (32 * ((m + 2 : ℕ) : ℤ) + 43) := by
    exact_mod_cast OMA.a270112_cf (m + 2)
  have h3 : (43 : ℤ) * a (m + 3) = 1344 * 43 ^ (m + 1) * (32 * ((m + 1 : ℕ) : ℤ) + 43) := by
    exact_mod_cast OMA.a270112_cf (m + 1)
  have h2 : (43 : ℤ) * a (m + 2) = 1344 * 43 ^ m * (32 * (m : ℤ) + 43) := by
    exact_mod_cast OMA.a270112_cf m
  have key : (43 : ℤ) * a (m + 4) = 43 * (86 * a (m + 3) - 1849 * a (m + 2)) := by
    push_cast at h4 h3
    linear_combination h4 - 86 * h3 + 1849 * h2
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a270112.main := by
  have v0 : a 0 = 0 := rfl
  have v1 : a 1 = 8 := by
    rw [OMA.a270112_val]; rfl
  have v2 : a 2 = 1344 := by
    have h := OMA.a270112_cf 0
    norm_num at h
    omega
  have v3 : a 3 = 100800 := by
    have h := OMA.a270112_cf 1
    norm_num at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simpa using OMA.a270112_rec m
  · have h8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
    have h86 : (86 : ℚ⟦X⟧) = C (86 : ℚ) := (map_ofNat C 86).symm
    have h656 : (656 : ℚ⟦X⟧) = C (656 : ℚ) := (map_ofNat C 656).symm
    have h1849 : (1849 : ℚ⟦X⟧) = C (1849 : ℚ) := (map_ofNat C 1849).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 43 * X) ^ 2 =
        PowerSeries.mk (fun n => (a n : ℚ)) - (86 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
          + (1849 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) := by ring
    have e2 : (8 * X * (1 + 82 * X + X ^ 2) : ℚ⟦X⟧) =
        (8 : ℚ⟦X⟧) * (1 * X ^ 1) + (656 : ℚ⟦X⟧) * (1 * X ^ 2) + (8 : ℚ⟦X⟧) * (1 * X ^ 3) := by ring
    rw [e1, e2, h8, h86, h656, h1849]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0]
    | 1 => simp [v0, v1]
    | 2 => simp [v0, v1, v2]; norm_num
    | 3 => simp [v1, v2, v3]; norm_num
    | (m + 4) =>
      have h := OMA.a270112_rec m
      have hq : (a (m + 4) : ℚ) = 86 * a (m + 3) - 1849 * a (m + 2) := by exact_mod_cast h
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
    have h := OMA.a270112_cf k
    have hq : (43 : ℚ) * a (k + 2) = 1344 * 43 ^ k * (32 * (k : ℚ) + 43) := by exact_mod_cast h
    have e : (((k + 2 : ℕ) : ℤ) - 3) = (k : ℤ) - 1 := by push_cast; ring
    rw [e, zpow_sub₀ (by norm_num : (43 : ℚ) ≠ 0), zpow_natCast, zpow_one]
    push_cast
    field_simp
    linear_combination hq
