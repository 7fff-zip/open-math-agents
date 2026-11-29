import OMAStatements.S_oeis_a188556
import Mathlib

open OMA.S_oeis_a188556 PowerSeries

/-- Number of walks with `n` steps in the digraph `B`, starting at `s`. -/
def OMA.a188556_W {α : Type} [Fintype α] (B : α → α → Prop) [DecidableRel B] : ℕ → α → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t : α, if B s t then OMA.a188556_W B n t else 0

theorem OMA.a188556_V {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B] (n : ℕ) :
    ∀ s : α, (∑ x : Fin (n + 1) → α,
      (if x 0 = s ∧ ∀ i : Fin n, B (x i.castSucc) (x i.succ) then 1 else 0)) = OMA.a188556_W B n s := by
  induction n with
  | zero =>
    intro s
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 1 => α))
      (fun p => if p.1 = s then 1 else 0)
      (fun x => if x 0 = s ∧ ∀ i : Fin 0, B (x i.castSucc) (x i.succ) then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin 1 → α) 0 = s ∧ _ then 1 else 0)
        simp only [Fin.cons_zero]
        apply if_congr _ rfl rfl
        constructor
        · intro h; exact ⟨h, fun i => i.elim0⟩
        · intro h; exact h.1)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    rfl
  | succ n ih =>
    intro s
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => α))
      (fun p => if p.1 = s ∧ B p.1 (p.2 0) ∧ ∀ i : Fin n, B (p.2 i.castSucc) (p.2 i.succ) then 1 else 0)
      (fun x => if x 0 = s ∧ ∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ) then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 2) → α) 0 = s ∧
          ∀ i : Fin (n + 1), B ((Fin.cons p.1 p.2 : Fin (n + 2) → α) i.castSucc)
            ((Fin.cons p.1 p.2 : Fin (n + 2) → α) i.succ) then 1 else 0)
        apply if_congr _ rfl rfl
        rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc])]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : α, (∑ y : Fin (n + 1) → α,
        (if a = s ∧ B a (y 0) ∧ ∀ i : Fin n, B (y i.castSucc) (y i.succ) then 1 else 0)) =
        if a = s then (∑ t : α, if B s t then OMA.a188556_W B n t else 0) else 0 := by
      intro a
      by_cases ha : a = s
      · subst ha
        rw [if_pos rfl]
        have h2 : ∀ t : α, (if B a t then OMA.a188556_W B n t else 0) =
            ∑ y : Fin (n + 1) → α,
              (if y 0 = t ∧ B a t ∧ ∀ i : Fin n, B (y i.castSucc) (y i.succ) then 1 else 0) := by
          intro t
          by_cases hb : B a t
          · rw [if_pos hb, ← ih t]
            apply Finset.sum_congr rfl
            intro y _
            apply if_congr _ rfl rfl
            constructor
            · rintro ⟨h3, h4⟩; exact ⟨h3, hb, h4⟩
            · rintro ⟨h3, -, h4⟩; exact ⟨h3, h4⟩
          · rw [if_neg hb]
            symm
            apply Finset.sum_eq_zero
            intro y _
            rw [if_neg]
            rintro ⟨-, h3, -⟩
            exact hb h3
        rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_eq_single (y 0)]
        · apply if_congr _ rfl rfl
          constructor
          · rintro ⟨-, h3, h4⟩; exact ⟨rfl, h3, h4⟩
          · rintro ⟨-, h3, h4⟩; exact ⟨rfl, h3, h4⟩
        · intro t _ ht
          rw [if_neg]
          rintro ⟨h3, -, -⟩
          exact ht h3.symm
        · intro h3
          exact absurd (Finset.mem_univ _) h3
      · rw [if_neg ha]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        rintro ⟨h3, -, -⟩
        exact ha h3
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    rfl

/-- The number of arrays all of whose pairs of consecutive rows are compatible is the total number
of walks. -/
theorem OMA.a188556_bridge {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B] (n : ℕ) :
    Nat.card {x : Fin (n + 1) → α // ∀ i : Fin n, B (x i.castSucc) (x i.succ)} = ∑ s : α, OMA.a188556_W B n s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun s _ => (OMA.a188556_V B n s).symm), Finset.sum_comm]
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


/-- Compatibility of two consecutive columns (both of them valid columns). -/
def OMA.a188556_B (c d : Fin 5 → Bool) : Prop :=
  (∀ i : Fin 5, ∀ hi : i.val + 1 < 5, ¬ (c i = false ∧ c ⟨i.val + 1, hi⟩ = true)) ∧
  (∀ i : Fin 5, ∀ hi : i.val + 1 < 5, ¬ (d i = false ∧ d ⟨i.val + 1, hi⟩ = true)) ∧
  (∀ i : Fin 5, ¬ (c i = false ∧ d i = true)) ∧
  (∀ i : Fin 5, ∀ hi : i.val + 1 < 5, ¬ (c i = false ∧ d ⟨i.val + 1, hi⟩ = true)) ∧
  (∀ i : Fin 5, ∀ hi : i.val + 1 < 5, ¬ (d i = false ∧ c ⟨i.val + 1, hi⟩ = true))

instance : DecidableRel OMA.a188556_B := fun c d => by
  unfold OMA.a188556_B
  infer_instance

theorem OMA.a188556_valid (m : ℕ) (g : Grid (m + 1 + 1)) :
    Valid g ↔ ∀ t : Fin (m + 1), OMA.a188556_B (fun i => g i t.castSucc) (fun i => g i t.succ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ t
    have hj : t.castSucc.val + 1 < m + 1 + 1 := by
      have := t.isLt
      simp only [Fin.val_castSucc]
      omega
    have e : (⟨t.castSucc.val + 1, hj⟩ : Fin (m + 1 + 1)) = t.succ := Fin.ext (by simp)
    refine ⟨fun i hi => h2 i t.castSucc hi, fun i hi => h2 i t.succ hi, fun i => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
    · have h := h1 i t.castSucc hj
      rw [e] at h
      exact h
    · have h := h3 i t.castSucc hi hj
      rw [e] at h
      exact h
    · have h := h4 i t.castSucc hi hj
      rw [e] at h
      exact h
  · intro h
    refine ⟨fun i j hj => ?_, fun i j hi => ?_, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · have e1 : (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = j := Fin.ext rfl
      have e2 : (⟨j.val, by omega⟩ : Fin (m + 1)).succ = ⟨j.val + 1, hj⟩ := Fin.ext rfl
      have h3 : ¬ (g i (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = false ∧
          g i (⟨j.val, by omega⟩ : Fin (m + 1)).succ = true) := (h ⟨j.val, by omega⟩).2.2.1 i
      rw [e1, e2] at h3
      exact h3
    · by_cases hj : j.val < m + 1
      · have e1 : (⟨j.val, hj⟩ : Fin (m + 1)).castSucc = j := Fin.ext rfl
        have h3 : ¬ (g i (⟨j.val, hj⟩ : Fin (m + 1)).castSucc = false ∧
            g ⟨i.val + 1, hi⟩ (⟨j.val, hj⟩ : Fin (m + 1)).castSucc = true) := (h ⟨j.val, hj⟩).1 i hi
        rw [e1] at h3
        exact h3
      · have e2 : (⟨m, by omega⟩ : Fin (m + 1)).succ = j := Fin.ext (by
          have := j.isLt
          simp only [Fin.succ_mk]
          omega)
        have h3 : ¬ (g i (⟨m, by omega⟩ : Fin (m + 1)).succ = false ∧
            g ⟨i.val + 1, hi⟩ (⟨m, by omega⟩ : Fin (m + 1)).succ = true) := (h ⟨m, by omega⟩).2.1 i hi
        rw [e2] at h3
        exact h3
    · have e1 : (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = j := Fin.ext rfl
      have e2 : (⟨j.val, by omega⟩ : Fin (m + 1)).succ = ⟨j.val + 1, hj⟩ := Fin.ext rfl
      have h3 : ¬ (g i (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = false ∧
          g ⟨i.val + 1, hi⟩ (⟨j.val, by omega⟩ : Fin (m + 1)).succ = true) :=
        (h ⟨j.val, by omega⟩).2.2.2.1 i hi
      rw [e1, e2] at h3
      exact h3
    · have e1 : (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = j := Fin.ext rfl
      have e2 : (⟨j.val, by omega⟩ : Fin (m + 1)).succ = ⟨j.val + 1, hj⟩ := Fin.ext rfl
      have h3 : ¬ (g i (⟨j.val, by omega⟩ : Fin (m + 1)).succ = false ∧
          g ⟨i.val + 1, hi⟩ (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = true) :=
        (h ⟨j.val, by omega⟩).2.2.2.2 i hi
      rw [e1, e2] at h3
      exact h3

/-- Transposition: a grid as its sequence of columns. -/
def OMA.a188556_E (N : ℕ) : Grid N ≃ (Fin N → Fin 5 → Bool) where
  toFun g := fun j i => g i j
  invFun x := fun i j => x j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem OMA.a188556_cnt (m : ℕ) :
    a (m + 1 + 1) = ((∑ s : Fin 5 → Bool, OMA.a188556_W OMA.a188556_B (m + 1) s : ℕ) : ℤ) := by
  rw [← OMA.a188556_bridge OMA.a188556_B (m + 1), Nat.card_eq_fintype_card, Fintype.card_subtype]
  show ((Finset.univ.filter (fun g : Grid (m + 1 + 1) => Valid g)).card : ℤ) = _
  congr 1
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (OMA.a188556_E (m + 1 + 1)) _ _ (fun g => ?_)
  exact if_congr (OMA.a188556_valid m g) rfl rfl

def OMA.a188556_e5 : (Fin 5 → Bool) ≃ Bool × Bool × Bool × Bool × Bool where
  toFun s := (s 0, s 1, s 2, s 3, s 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem OMA.a188556_sum5 (f : (Fin 5 → Bool) → ℕ) :
    ∑ s, f s = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, f ![b0, b1, b2, b3, b4] := by
  rw [Fintype.sum_equiv OMA.a188556_e5 f (fun p => f ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2])
    (fun s => by
      congr 1
      funext i
      fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

def OMA.a188556_ok (a0 a1 a2 a3 a4 : Bool) : Bool := (a0 || !a1) && (a1 || !a2) && (a2 || !a3) && (a3 || !a4)

def OMA.a188556_Bf (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool) : Bool :=
  ((a0 || !a1) && (a1 || !a2) && (a2 || !a3) && (a3 || !a4)) && ((b0 || !b1) && (b1 || !b2) && (b2 || !b3) && (b3 || !b4)) && (a0 || !b0) && (a1 || !b1) && (a2 || !b2) && (a3 || !b3) && (a4 || !b4) && (a0 || !b1) && (a1 || !b2) && (a2 || !b3) && (a3 || !b4) && (b0 || !a1) && (b1 || !a2) && (b2 || !a3) && (b3 || !a4)

set_option maxRecDepth 100000 in
theorem OMA.a188556_Bchar : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    OMA.a188556_B ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] ↔ OMA.a188556_Bf a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 = true := by
  decide +kernel

/-- Walks of `k` steps from height `h` with steps `0` or `-1`. -/
def OMA.a188556_Vv : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, 0 => OMA.a188556_Vv k 0
  | k + 1, h + 1 => OMA.a188556_Vv k (h + 1) + OMA.a188556_Vv k h

def OMA.a188556_T (k : ℕ) (a0 a1 a2 a3 a4 : Bool) : ℕ :=
  if OMA.a188556_ok a0 a1 a2 a3 a4 = true then
    OMA.a188556_Vv k (a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat)
  else if k = 0 then 1 else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.a188556_cls (k : ℕ) : ∀ a0 a1 a2 a3 a4 : Bool,
    OMA.a188556_W OMA.a188556_B k ![a0, a1, a2, a3, a4] = OMA.a188556_T k a0 a1 a2 a3 a4 := by
  induction k with
  | zero =>
    intro a0 a1 a2 a3 a4
    rw [OMA.a188556_W]
    unfold OMA.a188556_T
    by_cases h : OMA.a188556_ok a0 a1 a2 a3 a4 = true
    · rw [if_pos h]; rfl
    · rw [if_neg h, if_pos rfl]
  | succ k ih =>
    intro a0 a1 a2 a3 a4
    have v0 : OMA.a188556_Vv (k + 1) 0 = OMA.a188556_Vv k 0 := rfl
    have v1 : OMA.a188556_Vv (k + 1) 1 = OMA.a188556_Vv k 1 + OMA.a188556_Vv k 0 := rfl
    have v2 : OMA.a188556_Vv (k + 1) 2 = OMA.a188556_Vv k 2 + OMA.a188556_Vv k 1 := rfl
    have v3 : OMA.a188556_Vv (k + 1) 3 = OMA.a188556_Vv k 3 + OMA.a188556_Vv k 2 := rfl
    have v4 : OMA.a188556_Vv (k + 1) 4 = OMA.a188556_Vv k 4 + OMA.a188556_Vv k 3 := rfl
    have v5 : OMA.a188556_Vv (k + 1) 5 = OMA.a188556_Vv k 5 + OMA.a188556_Vv k 4 := rfl
    rw [OMA.a188556_W, OMA.a188556_sum5]
    simp only [OMA.a188556_Bchar, ih]
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
      simp [OMA.a188556_Bf, OMA.a188556_ok, OMA.a188556_T, Fintype.sum_bool, v0, v1, v2, v3, v4, v5] <;> omega

set_option maxHeartbeats 4000000 in
theorem OMA.a188556_tot (k : ℕ) : ∑ s : Fin 5 → Bool, OMA.a188556_W OMA.a188556_B (k + 1) s =
    OMA.a188556_Vv (k + 1) 0 + OMA.a188556_Vv (k + 1) 1 + OMA.a188556_Vv (k + 1) 2 + OMA.a188556_Vv (k + 1) 3
      + OMA.a188556_Vv (k + 1) 4 + OMA.a188556_Vv (k + 1) 5 := by
  rw [OMA.a188556_sum5]
  simp only [OMA.a188556_cls]
  simp [OMA.a188556_ok, OMA.a188556_T, Fintype.sum_bool]
  omega

/-- The row sums. -/
def OMA.a188556_S (k : ℕ) : ℤ :=
  ((OMA.a188556_Vv k 0 + OMA.a188556_Vv k 1 + OMA.a188556_Vv k 2 + OMA.a188556_Vv k 3 + OMA.a188556_Vv k 4
    + OMA.a188556_Vv k 5 : ℕ) : ℤ)

set_option maxRecDepth 100000 in
theorem OMA.a188556_a1 : a 1 = 6 := by decide +kernel

theorem OMA.a188556_aS (n : ℕ) : a (n + 1) = OMA.a188556_S n := by
  cases n with
  | zero => rw [OMA.a188556_a1]; rfl
  | succ m => rw [OMA.a188556_cnt, OMA.a188556_tot]; rfl

theorem OMA.a188556_Srec (k : ℕ) : OMA.a188556_S (k + 6) = 6 * OMA.a188556_S (k + 5) - 15 * OMA.a188556_S (k + 4)
    + 20 * OMA.a188556_S (k + 3) - 15 * OMA.a188556_S (k + 2) + 6 * OMA.a188556_S (k + 1) - OMA.a188556_S k := by
  unfold OMA.a188556_S
  have e0_0 : OMA.a188556_Vv (k + 1) 0 = OMA.a188556_Vv k 0 := rfl
  have e0_1 : OMA.a188556_Vv (k + 1) 1 = OMA.a188556_Vv k 1 + OMA.a188556_Vv k 0 := rfl
  have e0_2 : OMA.a188556_Vv (k + 1) 2 = OMA.a188556_Vv k 2 + OMA.a188556_Vv k 1 := rfl
  have e0_3 : OMA.a188556_Vv (k + 1) 3 = OMA.a188556_Vv k 3 + OMA.a188556_Vv k 2 := rfl
  have e0_4 : OMA.a188556_Vv (k + 1) 4 = OMA.a188556_Vv k 4 + OMA.a188556_Vv k 3 := rfl
  have e0_5 : OMA.a188556_Vv (k + 1) 5 = OMA.a188556_Vv k 5 + OMA.a188556_Vv k 4 := rfl
  have e1_0 : OMA.a188556_Vv (k + 2) 0 = OMA.a188556_Vv (k + 1) 0 := rfl
  have e1_1 : OMA.a188556_Vv (k + 2) 1 = OMA.a188556_Vv (k + 1) 1 + OMA.a188556_Vv (k + 1) 0 := rfl
  have e1_2 : OMA.a188556_Vv (k + 2) 2 = OMA.a188556_Vv (k + 1) 2 + OMA.a188556_Vv (k + 1) 1 := rfl
  have e1_3 : OMA.a188556_Vv (k + 2) 3 = OMA.a188556_Vv (k + 1) 3 + OMA.a188556_Vv (k + 1) 2 := rfl
  have e1_4 : OMA.a188556_Vv (k + 2) 4 = OMA.a188556_Vv (k + 1) 4 + OMA.a188556_Vv (k + 1) 3 := rfl
  have e1_5 : OMA.a188556_Vv (k + 2) 5 = OMA.a188556_Vv (k + 1) 5 + OMA.a188556_Vv (k + 1) 4 := rfl
  have e2_0 : OMA.a188556_Vv (k + 3) 0 = OMA.a188556_Vv (k + 2) 0 := rfl
  have e2_1 : OMA.a188556_Vv (k + 3) 1 = OMA.a188556_Vv (k + 2) 1 + OMA.a188556_Vv (k + 2) 0 := rfl
  have e2_2 : OMA.a188556_Vv (k + 3) 2 = OMA.a188556_Vv (k + 2) 2 + OMA.a188556_Vv (k + 2) 1 := rfl
  have e2_3 : OMA.a188556_Vv (k + 3) 3 = OMA.a188556_Vv (k + 2) 3 + OMA.a188556_Vv (k + 2) 2 := rfl
  have e2_4 : OMA.a188556_Vv (k + 3) 4 = OMA.a188556_Vv (k + 2) 4 + OMA.a188556_Vv (k + 2) 3 := rfl
  have e2_5 : OMA.a188556_Vv (k + 3) 5 = OMA.a188556_Vv (k + 2) 5 + OMA.a188556_Vv (k + 2) 4 := rfl
  have e3_0 : OMA.a188556_Vv (k + 4) 0 = OMA.a188556_Vv (k + 3) 0 := rfl
  have e3_1 : OMA.a188556_Vv (k + 4) 1 = OMA.a188556_Vv (k + 3) 1 + OMA.a188556_Vv (k + 3) 0 := rfl
  have e3_2 : OMA.a188556_Vv (k + 4) 2 = OMA.a188556_Vv (k + 3) 2 + OMA.a188556_Vv (k + 3) 1 := rfl
  have e3_3 : OMA.a188556_Vv (k + 4) 3 = OMA.a188556_Vv (k + 3) 3 + OMA.a188556_Vv (k + 3) 2 := rfl
  have e3_4 : OMA.a188556_Vv (k + 4) 4 = OMA.a188556_Vv (k + 3) 4 + OMA.a188556_Vv (k + 3) 3 := rfl
  have e3_5 : OMA.a188556_Vv (k + 4) 5 = OMA.a188556_Vv (k + 3) 5 + OMA.a188556_Vv (k + 3) 4 := rfl
  have e4_0 : OMA.a188556_Vv (k + 5) 0 = OMA.a188556_Vv (k + 4) 0 := rfl
  have e4_1 : OMA.a188556_Vv (k + 5) 1 = OMA.a188556_Vv (k + 4) 1 + OMA.a188556_Vv (k + 4) 0 := rfl
  have e4_2 : OMA.a188556_Vv (k + 5) 2 = OMA.a188556_Vv (k + 4) 2 + OMA.a188556_Vv (k + 4) 1 := rfl
  have e4_3 : OMA.a188556_Vv (k + 5) 3 = OMA.a188556_Vv (k + 4) 3 + OMA.a188556_Vv (k + 4) 2 := rfl
  have e4_4 : OMA.a188556_Vv (k + 5) 4 = OMA.a188556_Vv (k + 4) 4 + OMA.a188556_Vv (k + 4) 3 := rfl
  have e4_5 : OMA.a188556_Vv (k + 5) 5 = OMA.a188556_Vv (k + 4) 5 + OMA.a188556_Vv (k + 4) 4 := rfl
  have e5_0 : OMA.a188556_Vv (k + 6) 0 = OMA.a188556_Vv (k + 5) 0 := rfl
  have e5_1 : OMA.a188556_Vv (k + 6) 1 = OMA.a188556_Vv (k + 5) 1 + OMA.a188556_Vv (k + 5) 0 := rfl
  have e5_2 : OMA.a188556_Vv (k + 6) 2 = OMA.a188556_Vv (k + 5) 2 + OMA.a188556_Vv (k + 5) 1 := rfl
  have e5_3 : OMA.a188556_Vv (k + 6) 3 = OMA.a188556_Vv (k + 5) 3 + OMA.a188556_Vv (k + 5) 2 := rfl
  have e5_4 : OMA.a188556_Vv (k + 6) 4 = OMA.a188556_Vv (k + 5) 4 + OMA.a188556_Vv (k + 5) 3 := rfl
  have e5_5 : OMA.a188556_Vv (k + 6) 5 = OMA.a188556_Vv (k + 5) 5 + OMA.a188556_Vv (k + 5) 4 := rfl
  push_cast
  zify at e0_0 e0_1 e0_2 e0_3 e0_4 e0_5 e1_0 e1_1 e1_2 e1_3 e1_4 e1_5 e2_0 e2_1 e2_2 e2_3 e2_4 e2_5 e3_0 e3_1 e3_2 e3_3 e3_4 e3_5 e4_0 e4_1 e4_2 e4_3 e4_4 e4_5 e5_0 e5_1 e5_2 e5_3 e5_4 e5_5
  linarith

theorem OMA.a188556_rec (m : ℕ) : a (m + 7) = 6 * a (m + 6) - 15 * a (m + 5) + 20 * a (m + 4)
    - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) := by
  rw [OMA.a188556_aS (m + 6), OMA.a188556_aS (m + 5), OMA.a188556_aS (m + 4), OMA.a188556_aS (m + 3),
    OMA.a188556_aS (m + 2), OMA.a188556_aS (m + 1), OMA.a188556_aS m]
  exact OMA.a188556_Srec m

theorem OMA.a188556_v2 : a 2 = 11 := by
  rw [OMA.a188556_aS 1]; rfl

theorem OMA.a188556_v3 : a 3 = 20 := by
  rw [OMA.a188556_aS 2]; rfl

theorem OMA.a188556_v4 : a 4 = 36 := by
  rw [OMA.a188556_aS 3]; rfl

theorem OMA.a188556_v5 : a 5 = 64 := by
  rw [OMA.a188556_aS 4]; rfl

theorem OMA.a188556_v6 : a 6 = 112 := by
  rw [OMA.a188556_aS 5]; rfl

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188556.main := by
  have v0 : a 0 = 0 := rfl
  have v1 := OMA.a188556_a1
  refine ⟨?_, ?_⟩
  · have e1 : (mk a * (1 - X) ^ 6 : ℤ⟦X⟧) =
        mk a - (6 : ℤ⟦X⟧) * (mk a * X ^ 1) + (15 : ℤ⟦X⟧) * (mk a * X ^ 2) - (20 : ℤ⟦X⟧) * (mk a * X ^ 3) + (15 : ℤ⟦X⟧) * (mk a * X ^ 4) - (6 : ℤ⟦X⟧) * (mk a * X ^ 5) + mk a * X ^ 6 := by ring
    have e2 : (X * (6 - 25 * X + 44 * X ^ 2 - 39 * X ^ 3 + 18 * X ^ 4 - 3 * X ^ 5) : ℤ⟦X⟧) =
        (6 : ℤ⟦X⟧) * (1 * X ^ 1) - (25 : ℤ⟦X⟧) * (1 * X ^ 2) + (44 : ℤ⟦X⟧) * (1 * X ^ 3) - (39 : ℤ⟦X⟧) * (1 * X ^ 4) + (18 : ℤ⟦X⟧) * (1 * X ^ 5) - (3 : ℤ⟦X⟧) * (1 * X ^ 6) := by ring
    have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := (map_ofNat C 3).symm
    have h6 : (6 : ℤ⟦X⟧) = C (6 : ℤ) := (map_ofNat C 6).symm
    have h15 : (15 : ℤ⟦X⟧) = C (15 : ℤ) := (map_ofNat C 15).symm
    have h18 : (18 : ℤ⟦X⟧) = C (18 : ℤ) := (map_ofNat C 18).symm
    have h20 : (20 : ℤ⟦X⟧) = C (20 : ℤ) := (map_ofNat C 20).symm
    have h25 : (25 : ℤ⟦X⟧) = C (25 : ℤ) := (map_ofNat C 25).symm
    have h39 : (39 : ℤ⟦X⟧) = C (39 : ℤ) := (map_ofNat C 39).symm
    have h44 : (44 : ℤ⟦X⟧) = C (44 : ℤ) := (map_ofNat C 44).symm
    rw [e1, e2, h3, h6, h15, h18, h20, h25, h39, h44]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 1 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 2 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 3 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 4 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 5 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | 6 => simp [v0, v1, OMA.a188556_v2, OMA.a188556_v3, OMA.a188556_v4, OMA.a188556_v5, OMA.a188556_v6]
    | (m + 7) =>
      have h := OMA.a188556_rec m
      have c1 : (1 : ℕ) ≤ m + 7 := by omega
      have s1 : m + 7 - 1 = m + 6 := by omega
      have t1 : ¬ (m + 6 = 0) := by omega
      have c2 : (2 : ℕ) ≤ m + 7 := by omega
      have s2 : m + 7 - 2 = m + 5 := by omega
      have t2 : ¬ (m + 5 = 0) := by omega
      have c3 : (3 : ℕ) ≤ m + 7 := by omega
      have s3 : m + 7 - 3 = m + 4 := by omega
      have t3 : ¬ (m + 4 = 0) := by omega
      have c4 : (4 : ℕ) ≤ m + 7 := by omega
      have s4 : m + 7 - 4 = m + 3 := by omega
      have t4 : ¬ (m + 3 = 0) := by omega
      have c5 : (5 : ℕ) ≤ m + 7 := by omega
      have s5 : m + 7 - 5 = m + 2 := by omega
      have t5 : ¬ (m + 2 = 0) := by omega
      have c6 : (6 : ℕ) ≤ m + 7 := by omega
      have s6 : m + 7 - 6 = m + 1 := by omega
      have t6 : ¬ (m + 1 = 0) := by omega
      simp only [c1, s1, t1, c2, s2, t2, c3, s3, t3, c4, s4, t4, c5, s5, t5, c6, s6, t6, if_true, if_false]
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have h := OMA.a188556_rec m
    rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
    exact h
