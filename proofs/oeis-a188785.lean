import OMAStatements.S_oeis_a188785
import Mathlib

namespace OMA.P_oeis_a188785

private abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private lemma add4_eq_one {d1 d2 d3 d4 : ℕ} (h : d1 + d2 + d3 + d4 = 1) :
    (d1 = 1 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0) ∨
    (d1 = 0 ∧ d2 = 1 ∧ d3 = 0 ∧ d4 = 0) ∨
    (d1 = 0 ∧ d2 = 0 ∧ d3 = 1 ∧ d4 = 0) ∨
    (d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 1) := by
  omega

private lemma adj_iff_cases {n : ℕ} (p q : Cell n) :
    OMA.S_oeis_a188785.Adj p q ↔
      (((p.1 : ℤ) - q.1).natAbs = 1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2) ∨
      (p.1 = q.1 ∧ ((p.2.1 : ℤ) - q.2.1).natAbs = 1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2) ∨
      (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ((p.2.2.1 : ℤ) - q.2.2.1).natAbs = 1 ∧ p.2.2.2 = q.2.2.2) ∨
      (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧ ((p.2.2.2 : ℤ) - q.2.2.2).natAbs = 1) := by
  unfold OMA.S_oeis_a188785.Adj
  have hz : ∀ a b : Fin n, ((a : ℤ) - (b : ℤ)).natAbs = 0 ↔ a = b := fun a b => by
    rw [Int.natAbs_eq_zero, sub_eq_zero]
    exact ⟨fun h => Fin.ext (by exact_mod_cast h), fun h => by rw [h]⟩
  constructor
  · intro h
    rcases add4_eq_one h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; exact ⟨h1, (hz _ _).mp h2, (hz _ _).mp h3, (hz _ _).mp h4⟩
    · right; left; exact ⟨(hz _ _).mp h1, h2, (hz _ _).mp h3, (hz _ _).mp h4⟩
    · right; right; left; exact ⟨(hz _ _).mp h1, (hz _ _).mp h2, h3, (hz _ _).mp h4⟩
    · right; right; right; exact ⟨(hz _ _).mp h1, (hz _ _).mp h2, (hz _ _).mp h3, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rw [h1, (hz _ _).mpr h2, (hz _ _).mpr h3, (hz _ _).mpr h4]
    · rw [(hz _ _).mpr h1, h2, (hz _ _).mpr h3, (hz _ _).mpr h4]
    · rw [(hz _ _).mpr h1, (hz _ _).mpr h2, h3, (hz _ _).mpr h4]
    · rw [(hz _ _).mpr h1, (hz _ _).mpr h2, (hz _ _).mpr h3, h4]

private lemma adj_ne {n : ℕ} {p q : Cell n} (h : OMA.S_oeis_a188785.Adj p q) : p ≠ q := by
  rintro rfl
  unfold OMA.S_oeis_a188785.Adj at h
  simp at h

private lemma card_adj_1d (n : ℕ) :
    Fintype.card {ab : Fin n × Fin n // ((ab.1 : ℤ) - ab.2).natAbs = 1} = 2 * (n - 1) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have heq : {ab : Fin (m + 1) × Fin (m + 1) // ((ab.1 : ℤ) - ab.2).natAbs = 1} ≃
        Fin m ⊕ Fin m :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
          if hlt : a.1 < b.1 then
            Sum.inl ⟨a.1, by omega⟩
          else
            Sum.inr ⟨b.1, by
              have hne : a.1 ≠ b.1 := by
                intro heq; rw [heq] at hab; simp at hab
              omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl k => ⟨(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩), by
              change (((k.1 : ℤ) - ((k.1 + 1 : ℕ) : ℤ))).natAbs = 1
              omega⟩
          | Sum.inr k => ⟨(⟨k.1 + 1, by omega⟩, ⟨k.1, by omega⟩), by
              change ((((k.1 + 1 : ℕ) : ℤ) - (k.1 : ℤ))).natAbs = 1
              omega⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, hab⟩
          dsimp only at hab ⊢
          split_ifs with hlt
          · apply Subtype.ext
            refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
            dsimp only
            omega
          · apply Subtype.ext
            refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
            dsimp only
            omega
        right_inv := by
          rintro (k | k)
          · simp
          · simp }
    rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin]
    omega

private lemma a_eq (n : ℕ) : OMA.S_oeis_a188785.a n = 8 * (n - 1) * n ^ 3 := by
  classical
  unfold OMA.S_oeis_a188785.a
  have hwalk : {w : Fin 2 → Cell n // OMA.S_oeis_a188785.IsWalk w} ≃
      {pq : Cell n × Cell n // OMA.S_oeis_a188785.Adj pq.1 pq.2} :=
    { toFun := fun ⟨w, hw⟩ => ⟨(w 0, w 1), hw.2⟩
      invFun := fun ⟨⟨p, q⟩, hpq⟩ =>
        ⟨fun i => if i = 0 then p else q,
          ⟨by
            intro i j hij
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij (adj_ne hpq)
            · exact absurd hij.symm (adj_ne hpq)
            · rfl,
           by simpa using hpq⟩⟩
      left_inv := by
        rintro ⟨w, _⟩
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let A1 := {ab : Fin n × Fin n // ((ab.1 : ℤ) - ab.2).natAbs = 1}
  let B := Fin n × Fin n × Fin n
  have hpart : {pq : Cell n × Cell n // OMA.S_oeis_a188785.Adj pq.1 pq.2} ≃
      Fin 4 × A1 × B :=
    { toFun := fun ⟨⟨p, q⟩, hpq⟩ =>
        if h1 : ((p.1 : ℤ) - q.1).natAbs = 1 then
          (0, ⟨(p.1, q.1), h1⟩, (p.2.1, p.2.2.1, p.2.2.2))
        else if h2 : ((p.2.1 : ℤ) - q.2.1).natAbs = 1 then
          (1, ⟨(p.2.1, q.2.1), h2⟩, (p.1, p.2.2.1, p.2.2.2))
        else if h3 : ((p.2.2.1 : ℤ) - q.2.2.1).natAbs = 1 then
          (2, ⟨(p.2.2.1, q.2.2.1), h3⟩, (p.1, p.2.1, p.2.2.2))
        else
          (3, ⟨(p.2.2.2, q.2.2.2), by
            rcases (adj_iff_cases p q).mp hpq with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
            · exact h⟩, (p.1, p.2.1, p.2.2.1))
      invFun := fun ⟨axis, ⟨⟨a, b⟩, hab⟩, ⟨c1, c2, c3⟩⟩ =>
        match axis.1 with
        | 0 => ⟨((a, c1, c2, c3), (b, c1, c2, c3)), (adj_iff_cases _ _).mpr (Or.inl ⟨hab, rfl, rfl, rfl⟩)⟩
        | 1 => ⟨((c1, a, c2, c3), (c1, b, c2, c3)), (adj_iff_cases _ _).mpr (Or.inr (Or.inl ⟨rfl, hab, rfl, rfl⟩))⟩
        | 2 => ⟨((c1, c2, a, c3), (c1, c2, b, c3)), (adj_iff_cases _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hab, rfl⟩)))⟩
        | _ => ⟨((c1, c2, c3, a), (c1, c2, c3, b)), (adj_iff_cases _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hab⟩)))⟩
      left_inv := by
        rintro ⟨⟨⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩⟩, hpq⟩
        dsimp only at hpq ⊢
        rcases (adj_iff_cases (p1, p2, p3, p4) (q1, q2, q3, q4)).mp hpq with
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · dsimp only at h1 h2 h3 h4; simp [h1, h2, h3, h4]
        · dsimp only at h1 h2 h3 h4; simp [h1, h2, h3, h4]
        · dsimp only at h1 h2 h3 h4; simp [h1, h2, h3, h4]
        · dsimp only at h1 h2 h3; simp [h1, h2, h3]
      right_inv := by
        rintro ⟨axis, ⟨⟨a, b⟩, hab⟩, ⟨c1, c2, c3⟩⟩
        fin_cases axis
        · simp [hab]
        · simp [hab]
        · simp [hab]
        · simp }
  rw [Fintype.card_congr hwalk, Fintype.card_congr hpart,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hA1 : Fintype.card A1 = 2 * (n - 1) := card_adj_1d n
  have hB : Fintype.card B = n ^ 3 := by
    simp only [B, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hA1, hB]
  ring

private lemma a_int_eq (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a188785.a n : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 3 := by
  rw [a_eq n]
  push_cast [Nat.cast_sub hn]
  ring

private lemma a_recurrence (n : ℕ) (hn : 5 < n) :
    (OMA.S_oeis_a188785.a n : ℤ) =
      5 * (OMA.S_oeis_a188785.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a188785.a (n - 2) : ℤ) +
      10 * (OMA.S_oeis_a188785.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a188785.a (n - 4) : ℤ) +
      (OMA.S_oeis_a188785.a (n - 5) : ℤ) := by
  rw [a_int_eq n (by omega), a_int_eq (n - 1) (by omega), a_int_eq (n - 2) (by omega),
      a_int_eq (n - 3) (by omega), a_int_eq (n - 4) (by omega), a_int_eq (n - 5) (by omega)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 5 ≤ n)]
  push_cast
  ring

open PowerSeries in
private lemma gf_proved :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a188785.a n : ℚ)) *
      (1 - X) ^ 5 = 16 * X ^ 2 * (4 + 7 * X + X ^ 2) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a188785.a n : ℚ))
  have hlhs : F * ((1 - X) ^ 5 : PowerSeries ℚ) =
      F - C 5 * (X ^ 1 * F) + C 10 * (X ^ 2 * F) - C 10 * (X ^ 3 * F) +
      C 5 * (X ^ 4 * F) - X ^ 5 * F := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : (16 * X ^ 2 * (4 + 7 * X + X ^ 2) : PowerSeries ℚ) =
      C 64 * X ^ 2 + C 112 * X ^ 3 + C 16 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hlhs, hrhs]
  have h1 : OMA.S_oeis_a188785.a 1 = 0 := by rw [a_eq]; norm_num
  have h2 : OMA.S_oeis_a188785.a 2 = 64 := by rw [a_eq]; norm_num
  have h3 : OMA.S_oeis_a188785.a 3 = 432 := by rw [a_eq]; norm_num
  have h4 : OMA.S_oeis_a188785.a 4 = 1536 := by rw [a_eq]; norm_num
  have h5 : OMA.S_oeis_a188785.a 5 = 4000 := by rw [a_eq]; norm_num
  ext n
  have hF : ∀ m : ℕ, PowerSeries.coeff m F = if m = 0 then (0 : ℚ) else (OMA.S_oeis_a188785.a m : ℚ) :=
    fun m => PowerSeries.coeff_mk m _
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, hF]
  by_cases hn6 : 6 ≤ n
  · have hrec : (OMA.S_oeis_a188785.a n : ℚ) =
        5 * (OMA.S_oeis_a188785.a (n - 1) : ℚ) - 10 * (OMA.S_oeis_a188785.a (n - 2) : ℚ) +
        10 * (OMA.S_oeis_a188785.a (n - 3) : ℚ) - 5 * (OMA.S_oeis_a188785.a (n - 4) : ℚ) +
        (OMA.S_oeis_a188785.a (n - 5) : ℚ) := by
      exact_mod_cast a_recurrence n (by omega)
    have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have c5 : 5 ≤ n := by omega
    have n0 : n ≠ 0 := by omega
    have n1 : n - 1 ≠ 0 := by omega
    have n2 : n - 2 ≠ 0 := by omega
    have n3 : n - 3 ≠ 0 := by omega
    have n4 : n - 4 ≠ 0 := by omega
    have n5 : n - 5 ≠ 0 := by omega
    have e2 : n ≠ 2 := by omega
    have e3 : n ≠ 3 := by omega
    have e4 : n ≠ 4 := by omega
    simp only [c1, c2, c3, c4, c5, n0, n1, n2, n3, n4, n5, e2, e3, e4,
      ↓reduceIte, mul_zero, add_zero]
    linarith
  · interval_cases n <;> simp [h1, h2, h3, h4, h5] <;> norm_num

private lemma main_proved :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a188785.a n : ℚ)) *
      (1 - PowerSeries.X) ^ 5 =
      16 * PowerSeries.X ^ 2 * (4 + 7 * PowerSeries.X + PowerSeries.X ^ 2) ∧
    ∀ n : ℕ, 5 < n →
      (OMA.S_oeis_a188785.a n : ℤ) =
        5 * OMA.S_oeis_a188785.a (n - 1) - 10 * OMA.S_oeis_a188785.a (n - 2) +
        10 * OMA.S_oeis_a188785.a (n - 3) - 5 * OMA.S_oeis_a188785.a (n - 4) +
        OMA.S_oeis_a188785.a (n - 5) :=
  ⟨gf_proved, a_recurrence⟩

end OMA.P_oeis_a188785

theorem OMA.solution : type_of% @OMA.S_oeis_a188785.main :=
  OMA.P_oeis_a188785.main_proved
