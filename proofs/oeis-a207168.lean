import OMAStatements.S_oeis_a207168
import Mathlib

open OMA.S_oeis_a207168

/-- Number of ways to continue a pair of rows `s`, `t` by `n` further rows. -/
def OMA.a207168_W2 {α : Type} [Fintype α] (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] : ℕ → α → α → ℕ
  | 0, _, _ => 1
  | n + 1, s, t => ∑ u : α, if B t u ∧ T s t u then OMA.a207168_W2 B T n t u else 0

/-- The chain conditions on an array with `n + 2` rows. -/
def OMA.a207168_C {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) : Prop :=
  (∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))

instance OMA.a207168_decC {α : Type} (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] (n : ℕ) (x : Fin (n + 2) → α) : Decidable (OMA.a207168_C B T n x) :=
  inferInstanceAs (Decidable ((∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))))

theorem OMA.a207168_Ccons {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (a : α)
    (y : Fin (n + 2) → α) :
    OMA.a207168_C B T (n + 1) (Fin.cons a y) ↔ B a (y 0) ∧ T a (y 0) (y 1) ∧ OMA.a207168_C B T n y := by
  unfold OMA.a207168_C
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ (P := fun i : Fin (n + 1) =>
    T ((Fin.cons a y : Fin (n + 3) → α) i.castSucc.castSucc) ((Fin.cons a y : Fin (n + 3) → α) i.succ.castSucc)
      ((Fin.cons a y : Fin (n + 3) → α) i.succ.succ))]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.succ_zero_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem OMA.a207168_V2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    ∀ s t : α, (∑ x : Fin (n + 2) → α,
      (if x 0 = s ∧ x 1 = t ∧ OMA.a207168_C B T n x then 1 else 0)) =
        if B s t then OMA.a207168_W2 B T n s t else 0 := by
  induction n with
  | zero =>
    intro s t
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 => α))
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a207168_C B T 0 x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin 2 → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin 2 → α) 1 = t ∧
          OMA.a207168_C B T 0 (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        unfold OMA.a207168_C
        have e1 : (Fin.cons p.1 p.2 : Fin 2 → α) 1 = p.2 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [e1, Fin.cons_zero]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_, fun i => i.elim0⟩
          intro i
          obtain ⟨iv, hiv⟩ := i
          have hi : iv = 0 := by omega
          subst hi
          simpa using h3
        · rintro ⟨h1, h2, h3, -⟩
          refine ⟨h1, h2, ?_⟩
          have := h3 0
          simpa using this)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · dsimp only
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) α).symm
        (fun b => if s = s ∧ b = t ∧ B s b then 1 else 0)
        (fun y : Fin 1 → α => if s = s ∧ y 0 = t ∧ B s (y 0) then 1 else 0) (fun b => rfl)]
      rw [Finset.sum_eq_single t]
      · by_cases hb : B s t
        · rw [if_pos hb, if_pos ⟨rfl, rfl, hb⟩]; rfl
        · rw [if_neg hb, if_neg (fun h => hb h.2.2)]
      · intro b _ hb
        rw [if_neg (fun h => hb h.2.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => ha h.1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro s t
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 3) => α))
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) ∧ T p.1 (p.2 0) (p.2 1) ∧ OMA.a207168_C B T n p.2 then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a207168_C B T (n + 1) x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 3) → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = t ∧
          OMA.a207168_C B T (n + 1) (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        have e1 : (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = p.2 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [e1, Fin.cons_zero, OMA.a207168_Ccons])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · dsimp only
      by_cases hb : B s t
      · rw [if_pos hb]
        show _ = ∑ u : α, if B t u ∧ T s t u then OMA.a207168_W2 B T n t u else 0
        have h2 : ∀ u : α, (if B t u ∧ T s t u then OMA.a207168_W2 B T n t u else 0) =
            ∑ y : Fin (n + 2) → α,
              (if y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a207168_C B T n y then 1 else 0) := by
          intro u
          by_cases ht : T s t u
          · rw [← Finset.sum_congr rfl (fun y _ => (if_congr (show (y 0 = t ∧ y 1 = u ∧ OMA.a207168_C B T n y) ↔
                (y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a207168_C B T n y) from
                ⟨fun h => ⟨h.1, h.2.1, ht, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩) rfl rfl)), ih t u]
            by_cases hb2 : B t u
            · rw [if_pos hb2, if_pos ⟨hb2, ht⟩]
            · rw [if_neg hb2, if_neg (fun h => hb2 h.1)]
          · rw [if_neg (fun h => ht h.2)]
            symm
            apply Finset.sum_eq_zero
            intro y _
            rw [if_neg (fun h => ht h.2.2.1)]
        rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_eq_single (y 1)]
        · apply if_congr _ rfl rfl
          constructor
          · rintro ⟨-, h3, -, h5, h6⟩
            rw [h3] at h5
            exact ⟨h3, rfl, h5, h6⟩
          · rintro ⟨h3, -, h5, h6⟩
            refine ⟨rfl, h3, ?_, ?_, h6⟩
            · rw [h3]; exact hb
            · rw [h3]; exact h5
        · intro u _ hu
          rw [if_neg (fun h => hu h.2.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        rintro ⟨-, h3, h4, -⟩
        rw [h3] at h4
        exact hb h4
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => ha h.1)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The number of arrays with `n + 2` rows satisfying the chain conditions. -/
theorem OMA.a207168_bridge2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    Nat.card {x : Fin (n + 2) → α // OMA.a207168_C B T n x} =
      ∑ s : α, ∑ t : α, if B s t then OMA.a207168_W2 B T n s t else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h : ∀ x : Fin (n + 2) → α, (if OMA.a207168_C B T n x then 1 else 0) =
      ∑ s : α, ∑ t : α, if x 0 = s ∧ x 1 = t ∧ OMA.a207168_C B T n x then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (x 0), Finset.sum_eq_single (x 1)]
    · apply if_congr _ rfl rfl
      exact ⟨fun h => ⟨rfl, rfl, h⟩, fun h => h.2.2⟩
    · intro t _ ht
      rw [if_neg (fun h => ht h.2.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (fun h => hs h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact OMA.a207168_V2 B T n s t

theorem OMA.a207168_adj2 {α : Type} (P : α → α → Prop) (n : ℕ) (x : Fin (n + 1) → α) :
    (∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → P (x i) (x j)) ↔ ∀ i : Fin n, P (x i.castSucc) (x i.succ) := by
  constructor
  · intro h i
    exact h i.castSucc i.succ (by simp)
  · intro h i j hij
    have hi : i.val < n := by have := j.isLt; omega
    have e1 : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hij])
    have h' := h ⟨i.val, hi⟩
    rw [e1, e2] at h'
    exact h'

theorem OMA.a207168_adj3 {α : Type} (Q : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) :
    (∀ i j l : Fin (n + 2), (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → Q (x i) (x j) (x l)) ↔
      ∀ i : Fin n, Q (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) := by
  constructor
  · intro h i
    exact h i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp)
  · intro h i j l hij hjl
    have hi : i.val < n := by have := l.isLt; omega
    have e1 : (⟨i.val, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
    have e3 : (⟨i.val, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
    have h' := h ⟨i.val, hi⟩
    rw [e1, e2, e3] at h'
    exact h'

theorem OMA.a207168_card1 {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : Fin 1 → α // P (x 0)} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun x => rfl)

/-- Uniqueness of the digits in base `2 ^ 32`. -/
theorem OMA.a207168_dig (k : ℕ) : ∀ (c m : ℕ → ℕ), (∀ j, j < k → c j < 4294967296) → (∀ j, j < k → m j < 4294967296) →
    (∑ j ∈ Finset.range k, c j * 4294967296 ^ j) = (∑ j ∈ Finset.range k, m j * 4294967296 ^ j) →
    ∀ j, j < k → c j = m j := by
  induction k with
  | zero =>
    intro c m _ _ _ j hj
    omega
  | succ k ih =>
    intro c m hc hm h j hj
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e1 : ∀ f : ℕ → ℕ, (∑ j ∈ Finset.range k, f (j + 1) * 4294967296 ^ (j + 1)) =
        4294967296 * ∑ j ∈ Finset.range k, f (j + 1) * 4294967296 ^ j := by
      intro f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e1 c, e1 m, pow_zero, mul_one, mul_one] at h
    have hc0 := hc 0 (by omega)
    have hm0 := hm 0 (by omega)
    have h0 : c 0 = m 0 := by
      generalize (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) = Sc at h
      generalize (∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j) = Sm at h
      omega
    have hrest : (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) =
        ∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j := by
      generalize (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) = Sc at h
      generalize (∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j) = Sm at h
      omega
    rcases j with _ | j
    · exact h0
    · exact ih (fun j => c (j + 1)) (fun j => m (j + 1)) (fun j hj => hc (j + 1) (by omega))
        (fun j hj => hm (j + 1) (by omega)) hrest j (by omega)

/-- A sum of powers indexed by classes, regrouped by class. -/
theorem OMA.a207168_regroup {β : Type} (S : Finset β) (g : β → ℕ) (p : β → Prop) [DecidablePred p] (k : ℕ)
    (hg : ∀ u ∈ S, g u < k) (f : ℕ → ℕ) :
    (∑ u ∈ S, if p u then f (g u) else 0) =
      ∑ j ∈ Finset.range k, (S.filter (fun u => g u = j ∧ p u)).card * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.range k) (fun u hu => Finset.mem_range.mpr (hg u hu))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.filter_filter, Finset.card_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(Finset.mem_filter.mp hu).2]
  split_ifs <;> simp

/-- Entry `j` of a row (`0` outside the row). -/
def OMA.a207168_g (u : Fin 7 → Fin 2) (j : ℕ) : ℕ := if h : j < 7 then (u ⟨j, h⟩ : ℕ) else 0

/-- A row avoids the two horizontal patterns. -/
def OMA.a207168_Row (u : Fin 7 → Fin 2) : Prop :=
  ∀ j < 7 - 2, (OMA.a207168_g u j, OMA.a207168_g u (j + 1), OMA.a207168_g u (j + 2)) ≠ (0, 0, 0) ∧ (OMA.a207168_g u j, OMA.a207168_g u (j + 1), OMA.a207168_g u (j + 2)) ≠ (1, 0, 1)

/-- Three consecutive rows avoid the two vertical patterns in every column. -/
def OMA.a207168_T (u v w : Fin 7 → Fin 2) : Prop :=
  ∀ j < 7, (OMA.a207168_g u j, OMA.a207168_g v j, OMA.a207168_g w j) ≠ (0, 0, 1) ∧ (OMA.a207168_g u j, OMA.a207168_g v j, OMA.a207168_g w j) ≠ (1, 0, 1)

instance OMA.a207168_dRow (u : Fin 7 → Fin 2) : Decidable (OMA.a207168_Row u) :=
  inferInstanceAs (Decidable (∀ j < 7 - 2, (OMA.a207168_g u j, OMA.a207168_g u (j + 1), OMA.a207168_g u (j + 2)) ≠ (0, 0, 0) ∧ (OMA.a207168_g u j, OMA.a207168_g u (j + 1), OMA.a207168_g u (j + 2)) ≠ (1, 0, 1)))

instance OMA.a207168_dT (u v w : Fin 7 → Fin 2) : Decidable (OMA.a207168_T u v w) :=
  inferInstanceAs (Decidable (∀ j < 7, (OMA.a207168_g u j, OMA.a207168_g v j, OMA.a207168_g w j) ≠ (0, 0, 1) ∧ (OMA.a207168_g u j, OMA.a207168_g v j, OMA.a207168_g w j) ≠ (1, 0, 1)))

/-- Compatibility of two consecutive rows (with the row conditions). -/
abbrev OMA.a207168_B (u v : Fin 7 → Fin 2) : Prop := OMA.a207168_Row u ∧ OMA.a207168_Row v

theorem OMA.a207168_hget {L : ℕ} (x : Fin L → Fin 7 → Fin 2) (i : Fin L) (j : ℕ) : get x i.val j = OMA.a207168_g (x i) j := by
  unfold OMA.S_oeis_a207168.get OMA.a207168_g
  by_cases hj : j < 7
  · rw [dif_pos ⟨i.isLt, hj⟩, dif_pos hj]
  · rw [dif_neg (fun h => hj h.2), dif_neg hj]

theorem OMA.a207168_avH {L : ℕ} (x : Fin L → Fin 7 → Fin 2) :
    (∀ i < L, ∀ j < 7 - 2, (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 0, 0) ∧ (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (1, 0, 1)) ↔ ∀ i : Fin L, OMA.a207168_Row (x i) := by
  constructor
  · intro h i j hj
    have h1 := h i.val i.isLt j hj
    rw [OMA.a207168_hget x i j, OMA.a207168_hget x i (j + 1), OMA.a207168_hget x i (j + 2)] at h1
    exact h1
  · intro h i hi j hj
    have h1 := h ⟨i, hi⟩ j hj
    have e : ∀ j, get x i j = OMA.a207168_g (x ⟨i, hi⟩) j := fun j => OMA.a207168_hget x ⟨i, hi⟩ j
    rw [e j, e (j + 1), e (j + 2)]
    exact h1

theorem OMA.a207168_avV (n : ℕ) (x : Fin (n + 2) → Fin 7 → Fin 2) :
    (∀ i < n + 2 - 2, ∀ j < 7, (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (0, 0, 1) ∧ (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (1, 0, 1)) ↔
      ∀ i : Fin n, OMA.a207168_T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) := by
  constructor
  · intro h i j hj
    have h1 := h i.val (by have := i.isLt; omega) j hj
    have e0 := OMA.a207168_hget x i.castSucc.castSucc j
    have e1 := OMA.a207168_hget x i.succ.castSucc j
    have e2 := OMA.a207168_hget x i.succ.succ j
    rw [show (i.castSucc.castSucc : Fin (n + 2)).val = i.val by simp] at e0
    rw [show (i.succ.castSucc : Fin (n + 2)).val = i.val + 1 by simp] at e1
    rw [show (i.succ.succ : Fin (n + 2)).val = i.val + 2 by simp <;> omega] at e2
    rw [e0, e1, e2] at h1
    exact h1
  · intro h i hi j hj
    have hi' : i < n := by omega
    have h1 := h ⟨i, hi'⟩ j hj
    have e0 := OMA.a207168_hget x (⟨i, hi'⟩ : Fin n).castSucc.castSucc j
    have e1 := OMA.a207168_hget x (⟨i, hi'⟩ : Fin n).succ.castSucc j
    have e2 := OMA.a207168_hget x (⟨i, hi'⟩ : Fin n).succ.succ j
    rw [show ((⟨i, hi'⟩ : Fin n).castSucc.castSucc : Fin (n + 2)).val = i by simp] at e0
    rw [show ((⟨i, hi'⟩ : Fin n).succ.castSucc : Fin (n + 2)).val = i + 1 by simp] at e1
    rw [show ((⟨i, hi'⟩ : Fin n).succ.succ : Fin (n + 2)).val = i + 2 by simp <;> omega] at e2
    rw [e0, e1, e2]
    exact h1

theorem OMA.a207168_good (n : ℕ) (x : Fin (n + 2) → Fin 7 → Fin 2) :
    avoids x = true ↔ OMA.a207168_C OMA.a207168_B OMA.a207168_T n x := by
  unfold avoids OMA.a207168_C
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, hv⟩
    have hh' := (OMA.a207168_avH x).mp hh
    exact ⟨fun i => ⟨hh' _, hh' _⟩, (OMA.a207168_avV n x).mp hv⟩
  · rintro ⟨hb, hv⟩
    refine ⟨(OMA.a207168_avH x).mpr ?_, (OMA.a207168_avV n x).mpr hv⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := (hb 0).1
      simpa using h0
    · exact (hb j).2

/-- Bit tables of the compatible pairs of rows, one number per first row. -/
def OMA.a207168_tBL : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0x0, 0xd20c00d00000d200d20c00d0d20c0000, 0xd20c00d00000d200d20c00d0d20c0000]

/-- Tables of the classes of the pairs of rows, one number per first row, eight bits per second row. -/
def OMA.a207168_ctL : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0x0, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000, 0xb08000400000900000000000a05000000000000000000000a06000200000000000000000000000000000000000000000902000100000100000000000000000008070003000002000000000006020000000000000000000005020001000000000403000100000100000000000201000000000000000000000000000000000000]

/-- The class of a pair of consecutive rows. -/
def OMA.a207168_clsT (v0 v1 v2 v3 v4 v5 v6 u0 u1 u2 u3 u4 u5 u6 : Fin 2) : ℕ :=
  (OMA.a207168_ctL.getD (((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) * 2 + v6.val) 0 >>> (8 * (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val))) % 256

def OMA.a207168_cls (s t : Fin 7 → Fin 2) : ℕ :=
  OMA.a207168_clsT (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)

def OMA.a207168_M : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 3, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0], [0, 4, 4, 2, 1, 1, 1, 1, 1, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0], [0, 6, 6, 2, 2, 2, 2, 1, 2, 2, 2, 1]]

def OMA.a207168_sz : List ℕ := [0, 168, 168, 56, 56, 56, 56, 28, 56, 56, 56, 28]

def OMA.a207168_e (α : Type) : (Fin 7 → α) ≃ α × α × α × α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3, f 4, f 5, f 6)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem OMA.a207168_eta (s : Fin 7 → Fin 2) : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6] := by
  funext i
  fin_cases i <;> rfl

theorem OMA.a207168_sumT (F : (Fin 7 → Fin 2) → ℕ) :
    (∑ t : Fin 7 → Fin 2, F t) = ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2, ∑ u6 : Fin 2, F ![u0, u1, u2, u3, u4, u5, u6] := by
  rw [← Fintype.sum_equiv (OMA.a207168_e (Fin 2)).symm
    (fun p => F ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2]) F (fun p => rfl)]
  simp only [Fintype.sum_prod_type]

set_option maxRecDepth 1000000 in
theorem OMA.a207168_hB : ∀ v0 v1 v2 v3 v4 v5 v6 u0 u1 u2 u3 u4 u5 u6 : Fin 2,
    OMA.a207168_B ![v0, v1, v2, v3, v4, v5, v6] ![u0, u1, u2, u3, u4, u5, u6] ↔ Nat.testBit (OMA.a207168_tBL.getD (((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) * 2 + v6.val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_cltT : ∀ v0 v1 v2 v3 v4 v5 v6 u0 u1 u2 u3 u4 u5 u6 : Fin 2, OMA.a207168_clsT v0 v1 v2 v3 v4 v5 v6 u0 u1 u2 u3 u4 u5 u6 < 12 := by
  decide +kernel

/-- For each class, its row of the class matrix as one number in base `2 ^ 32`. -/
def OMA.a207168_R : List ℕ := [0x0, 0x100000000, 0x10000000100000000, 0x1000000000000000200000000, 0x100000001000000010000000300000000, 0x10000000000000000000000010000000100000000, 0x1000000000000000000000000000000020000000100000000, 0x100000000000000000000000000000002000000020000000300000000, 0x10000000100000001000000010000000100000002000000040000000400000000, 0x1000000000000000000000000000000000000000000000000000000010000000200000000, 0x100000000000000000000000000000001000000010000000000000000000000020000000100000000, 0x10000000200000002000000020000000100000002000000020000000200000002000000060000000600000000]

def OMA.a207168_SZ : ℕ := 0x1c0000003800000038000000380000001c00000038000000380000003800000038000000a8000000a800000000

set_option maxRecDepth 1000000 in
theorem OMA.a207168_hR : ∀ c : Fin 12, OMA.a207168_R.getD c.val 0 =
    ∑ j ∈ Finset.range 12, (OMA.a207168_M.getD (c.val) []).getD (j) 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_hMlt : ∀ c j : Fin 12, (OMA.a207168_M.getD (c.val) []).getD (j.val) 0 < 4294967296 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_hSZ : OMA.a207168_SZ = ∑ j ∈ Finset.range 12, OMA.a207168_sz.getD j 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_hszlt : ∀ j : Fin 12, OMA.a207168_sz.getD j.val 0 < 4294967296 := by
  decide +kernel

theorem OMA.a207168_cardA : Fintype.card (Fin 7 → Fin 2) = 128 := by
  simp

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0000111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0001111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0010111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0011111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0100111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0101111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0110111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE0111111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1000111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1001111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1010111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1011111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1100111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1101111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1110111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111000 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111001 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111010 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111011 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111100 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111101 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111110 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207168_nbE1111111 : ∀ u0 u1 u2 u3 u4 u5 u6 : Fin 2, Nat.testBit (OMA.a207168_tBL.getD ((((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2, ∑ w6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) 0) (((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) * 2 + w6.val) = true ∧ OMA.a207168_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5, u6] ![w0, w1, w2, w3, w4, w5, w6] then 4294967296 ^ (OMA.a207168_clsT u0 u1 u2 u3 u4 u5 u6 w0 w1 w2 w3 w4 w5 w6) else 0)) =
      OMA.a207168_R.getD (OMA.a207168_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5 u6) 0 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a207168_nbE (s t : Fin 7 → Fin 2) (hb : OMA.a207168_B s t) :
    (∑ u : Fin 7 → Fin 2, if OMA.a207168_B t u ∧ OMA.a207168_T s t u then 4294967296 ^ (OMA.a207168_cls t u) else 0) =
      OMA.a207168_R.getD (OMA.a207168_cls s t) 0 := by
  rw [OMA.a207168_sumT]
  rw [OMA.a207168_eta s, OMA.a207168_eta t] at hb ⊢
  simp (maxSteps := 100000000) only [OMA.a207168_hB] at hb ⊢
  have h0000000 := OMA.a207168_nbE0000000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000001 := OMA.a207168_nbE0000001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000010 := OMA.a207168_nbE0000010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000011 := OMA.a207168_nbE0000011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000100 := OMA.a207168_nbE0000100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000101 := OMA.a207168_nbE0000101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000110 := OMA.a207168_nbE0000110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0000111 := OMA.a207168_nbE0000111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001000 := OMA.a207168_nbE0001000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001001 := OMA.a207168_nbE0001001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001010 := OMA.a207168_nbE0001010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001011 := OMA.a207168_nbE0001011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001100 := OMA.a207168_nbE0001100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001101 := OMA.a207168_nbE0001101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001110 := OMA.a207168_nbE0001110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0001111 := OMA.a207168_nbE0001111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010000 := OMA.a207168_nbE0010000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010001 := OMA.a207168_nbE0010001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010010 := OMA.a207168_nbE0010010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010011 := OMA.a207168_nbE0010011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010100 := OMA.a207168_nbE0010100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010101 := OMA.a207168_nbE0010101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010110 := OMA.a207168_nbE0010110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0010111 := OMA.a207168_nbE0010111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011000 := OMA.a207168_nbE0011000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011001 := OMA.a207168_nbE0011001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011010 := OMA.a207168_nbE0011010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011011 := OMA.a207168_nbE0011011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011100 := OMA.a207168_nbE0011100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011101 := OMA.a207168_nbE0011101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011110 := OMA.a207168_nbE0011110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0011111 := OMA.a207168_nbE0011111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100000 := OMA.a207168_nbE0100000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100001 := OMA.a207168_nbE0100001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100010 := OMA.a207168_nbE0100010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100011 := OMA.a207168_nbE0100011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100100 := OMA.a207168_nbE0100100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100101 := OMA.a207168_nbE0100101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100110 := OMA.a207168_nbE0100110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0100111 := OMA.a207168_nbE0100111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101000 := OMA.a207168_nbE0101000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101001 := OMA.a207168_nbE0101001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101010 := OMA.a207168_nbE0101010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101011 := OMA.a207168_nbE0101011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101100 := OMA.a207168_nbE0101100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101101 := OMA.a207168_nbE0101101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101110 := OMA.a207168_nbE0101110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0101111 := OMA.a207168_nbE0101111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110000 := OMA.a207168_nbE0110000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110001 := OMA.a207168_nbE0110001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110010 := OMA.a207168_nbE0110010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110011 := OMA.a207168_nbE0110011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110100 := OMA.a207168_nbE0110100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110101 := OMA.a207168_nbE0110101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110110 := OMA.a207168_nbE0110110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0110111 := OMA.a207168_nbE0110111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111000 := OMA.a207168_nbE0111000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111001 := OMA.a207168_nbE0111001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111010 := OMA.a207168_nbE0111010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111011 := OMA.a207168_nbE0111011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111100 := OMA.a207168_nbE0111100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111101 := OMA.a207168_nbE0111101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111110 := OMA.a207168_nbE0111110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h0111111 := OMA.a207168_nbE0111111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000000 := OMA.a207168_nbE1000000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000001 := OMA.a207168_nbE1000001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000010 := OMA.a207168_nbE1000010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000011 := OMA.a207168_nbE1000011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000100 := OMA.a207168_nbE1000100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000101 := OMA.a207168_nbE1000101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000110 := OMA.a207168_nbE1000110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1000111 := OMA.a207168_nbE1000111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001000 := OMA.a207168_nbE1001000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001001 := OMA.a207168_nbE1001001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001010 := OMA.a207168_nbE1001010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001011 := OMA.a207168_nbE1001011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001100 := OMA.a207168_nbE1001100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001101 := OMA.a207168_nbE1001101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001110 := OMA.a207168_nbE1001110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1001111 := OMA.a207168_nbE1001111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010000 := OMA.a207168_nbE1010000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010001 := OMA.a207168_nbE1010001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010010 := OMA.a207168_nbE1010010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010011 := OMA.a207168_nbE1010011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010100 := OMA.a207168_nbE1010100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010101 := OMA.a207168_nbE1010101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010110 := OMA.a207168_nbE1010110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1010111 := OMA.a207168_nbE1010111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011000 := OMA.a207168_nbE1011000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011001 := OMA.a207168_nbE1011001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011010 := OMA.a207168_nbE1011010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011011 := OMA.a207168_nbE1011011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011100 := OMA.a207168_nbE1011100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011101 := OMA.a207168_nbE1011101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011110 := OMA.a207168_nbE1011110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1011111 := OMA.a207168_nbE1011111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100000 := OMA.a207168_nbE1100000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100001 := OMA.a207168_nbE1100001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100010 := OMA.a207168_nbE1100010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100011 := OMA.a207168_nbE1100011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100100 := OMA.a207168_nbE1100100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100101 := OMA.a207168_nbE1100101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100110 := OMA.a207168_nbE1100110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1100111 := OMA.a207168_nbE1100111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101000 := OMA.a207168_nbE1101000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101001 := OMA.a207168_nbE1101001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101010 := OMA.a207168_nbE1101010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101011 := OMA.a207168_nbE1101011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101100 := OMA.a207168_nbE1101100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101101 := OMA.a207168_nbE1101101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101110 := OMA.a207168_nbE1101110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1101111 := OMA.a207168_nbE1101111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110000 := OMA.a207168_nbE1110000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110001 := OMA.a207168_nbE1110001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110010 := OMA.a207168_nbE1110010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110011 := OMA.a207168_nbE1110011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110100 := OMA.a207168_nbE1110100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110101 := OMA.a207168_nbE1110101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110110 := OMA.a207168_nbE1110110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1110111 := OMA.a207168_nbE1110111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111000 := OMA.a207168_nbE1111000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111001 := OMA.a207168_nbE1111001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111010 := OMA.a207168_nbE1111010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111011 := OMA.a207168_nbE1111011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111100 := OMA.a207168_nbE1111100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111101 := OMA.a207168_nbE1111101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111110 := OMA.a207168_nbE1111110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have h1111111 := OMA.a207168_nbE1111111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  generalize t 0 = b0 at *
  generalize t 1 = b1 at *
  generalize t 2 = b2 at *
  generalize t 3 = b3 at *
  generalize t 4 = b4 at *
  generalize t 5 = b5 at *
  generalize t 6 = b6 at *
  generalize hs0 : s 0 = a0 at *
  generalize hs1 : s 1 = a1 at *
  generalize hs2 : s 2 = a2 at *
  generalize hs3 : s 3 = a3 at *
  generalize hs4 : s 4 = a4 at *
  generalize hs5 : s 5 = a5 at *
  generalize hs6 : s 6 = a6 at *
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;> fin_cases a5 <;> fin_cases a6
  · exact h0000000 hb
  · exact h0000001 hb
  · exact h0000010 hb
  · exact h0000011 hb
  · exact h0000100 hb
  · exact h0000101 hb
  · exact h0000110 hb
  · exact h0000111 hb
  · exact h0001000 hb
  · exact h0001001 hb
  · exact h0001010 hb
  · exact h0001011 hb
  · exact h0001100 hb
  · exact h0001101 hb
  · exact h0001110 hb
  · exact h0001111 hb
  · exact h0010000 hb
  · exact h0010001 hb
  · exact h0010010 hb
  · exact h0010011 hb
  · exact h0010100 hb
  · exact h0010101 hb
  · exact h0010110 hb
  · exact h0010111 hb
  · exact h0011000 hb
  · exact h0011001 hb
  · exact h0011010 hb
  · exact h0011011 hb
  · exact h0011100 hb
  · exact h0011101 hb
  · exact h0011110 hb
  · exact h0011111 hb
  · exact h0100000 hb
  · exact h0100001 hb
  · exact h0100010 hb
  · exact h0100011 hb
  · exact h0100100 hb
  · exact h0100101 hb
  · exact h0100110 hb
  · exact h0100111 hb
  · exact h0101000 hb
  · exact h0101001 hb
  · exact h0101010 hb
  · exact h0101011 hb
  · exact h0101100 hb
  · exact h0101101 hb
  · exact h0101110 hb
  · exact h0101111 hb
  · exact h0110000 hb
  · exact h0110001 hb
  · exact h0110010 hb
  · exact h0110011 hb
  · exact h0110100 hb
  · exact h0110101 hb
  · exact h0110110 hb
  · exact h0110111 hb
  · exact h0111000 hb
  · exact h0111001 hb
  · exact h0111010 hb
  · exact h0111011 hb
  · exact h0111100 hb
  · exact h0111101 hb
  · exact h0111110 hb
  · exact h0111111 hb
  · exact h1000000 hb
  · exact h1000001 hb
  · exact h1000010 hb
  · exact h1000011 hb
  · exact h1000100 hb
  · exact h1000101 hb
  · exact h1000110 hb
  · exact h1000111 hb
  · exact h1001000 hb
  · exact h1001001 hb
  · exact h1001010 hb
  · exact h1001011 hb
  · exact h1001100 hb
  · exact h1001101 hb
  · exact h1001110 hb
  · exact h1001111 hb
  · exact h1010000 hb
  · exact h1010001 hb
  · exact h1010010 hb
  · exact h1010011 hb
  · exact h1010100 hb
  · exact h1010101 hb
  · exact h1010110 hb
  · exact h1010111 hb
  · exact h1011000 hb
  · exact h1011001 hb
  · exact h1011010 hb
  · exact h1011011 hb
  · exact h1011100 hb
  · exact h1011101 hb
  · exact h1011110 hb
  · exact h1011111 hb
  · exact h1100000 hb
  · exact h1100001 hb
  · exact h1100010 hb
  · exact h1100011 hb
  · exact h1100100 hb
  · exact h1100101 hb
  · exact h1100110 hb
  · exact h1100111 hb
  · exact h1101000 hb
  · exact h1101001 hb
  · exact h1101010 hb
  · exact h1101011 hb
  · exact h1101100 hb
  · exact h1101101 hb
  · exact h1101110 hb
  · exact h1101111 hb
  · exact h1110000 hb
  · exact h1110001 hb
  · exact h1110010 hb
  · exact h1110011 hb
  · exact h1110100 hb
  · exact h1110101 hb
  · exact h1110110 hb
  · exact h1110111 hb
  · exact h1111000 hb
  · exact h1111001 hb
  · exact h1111010 hb
  · exact h1111011 hb
  · exact h1111100 hb
  · exact h1111101 hb
  · exact h1111110 hb
  · exact h1111111 hb

theorem OMA.a207168_nb (s t : Fin 7 → Fin 2) (hb : OMA.a207168_B s t) (j : ℕ) (hj : j < 12) :
    (Finset.univ.filter (fun u : Fin 7 → Fin 2 => OMA.a207168_cls t u = j ∧ (OMA.a207168_B t u ∧ OMA.a207168_T s t u))).card =
      (OMA.a207168_M.getD (OMA.a207168_cls s t) []).getD (j) 0 := by
  have hc : OMA.a207168_cls s t < 12 := OMA.a207168_cltT _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine OMA.a207168_dig 12
    (fun j => (Finset.univ.filter (fun u : Fin 7 → Fin 2 => OMA.a207168_cls t u = j ∧ (OMA.a207168_B t u ∧ OMA.a207168_T s t u))).card)
    (fun j => (OMA.a207168_M.getD (OMA.a207168_cls s t) []).getD (j) 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_le_univ _) (by rw [OMA.a207168_cardA]; norm_num)
  · intro j hj'
    exact OMA.a207168_hMlt ⟨_, hc⟩ ⟨j, hj'⟩
  · exact (OMA.a207168_regroup Finset.univ (fun u : Fin 7 → Fin 2 => OMA.a207168_cls t u) (fun u => OMA.a207168_B t u ∧ OMA.a207168_T s t u) 12
      (fun u _ => OMA.a207168_cltT _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      ((OMA.a207168_nbE s t hb).trans (OMA.a207168_hR ⟨_, hc⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.a207168_szET :
    (∑ v0 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2, ∑ v3 : Fin 2, ∑ v4 : Fin 2, ∑ v5 : Fin 2, ∑ v6 : Fin 2, ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2, ∑ u6 : Fin 2,
      (if Nat.testBit (OMA.a207168_tBL.getD (((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) * 2 + v6.val) 0) (((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) * 2 + u6.val) = true then 4294967296 ^ (OMA.a207168_clsT v0 v1 v2 v3 v4 v5 v6 u0 u1 u2 u3 u4 u5 u6) else 0)) = OMA.a207168_SZ := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a207168_szE :
    (∑ s : Fin 7 → Fin 2, ∑ t : Fin 7 → Fin 2, if OMA.a207168_B s t then 4294967296 ^ (OMA.a207168_cls s t) else 0) = OMA.a207168_SZ := by
  rw [OMA.a207168_sumT]
  simp (maxSteps := 100000000) only [OMA.a207168_sumT]
  have h := OMA.a207168_szET
  simp (maxSteps := 100000000) only [← OMA.a207168_hB] at h
  exact h

theorem OMA.a207168_szc (j : ℕ) (hj : j < 12) :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 7 → Fin 2) × (Fin 7 → Fin 2) => OMA.a207168_cls p.1 p.2 = j ∧ OMA.a207168_B p.1 p.2)).card = OMA.a207168_sz.getD j 0 := by
  refine OMA.a207168_dig 12
    (fun j => ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 7 → Fin 2) × (Fin 7 → Fin 2) => OMA.a207168_cls p.1 p.2 = j ∧ OMA.a207168_B p.1 p.2)).card)
    (fun j => OMA.a207168_sz.getD j 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_filter_le _ _)
      (by rw [Finset.card_product, Finset.card_univ, OMA.a207168_cardA]; norm_num)
  · intro j hj'
    exact OMA.a207168_hszlt ⟨j, hj'⟩
  · exact (OMA.a207168_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 7 → Fin 2) × (Fin 7 → Fin 2) => OMA.a207168_cls p.1 p.2)
      (fun p => OMA.a207168_B p.1 p.2) 12 (fun p _ => OMA.a207168_cltT _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      (((Finset.sum_product' Finset.univ Finset.univ
        (fun s t : Fin 7 → Fin 2 => if OMA.a207168_B s t then 4294967296 ^ (OMA.a207168_cls s t) else 0)).trans OMA.a207168_szE).trans
        OMA.a207168_hSZ)

def OMA.a207168_w : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => ∑ j ∈ Finset.range 12, (OMA.a207168_M.getD (i) []).getD (j) 0 * OMA.a207168_w n j

theorem OMA.a207168_lump (n : ℕ) : ∀ s t : Fin 7 → Fin 2, OMA.a207168_B s t →
    OMA.a207168_W2 OMA.a207168_B OMA.a207168_T n s t = OMA.a207168_w n (OMA.a207168_cls s t) := by
  induction n with
  | zero => intro s t _; rfl
  | succ n ih =>
    intro s t hb
    show (∑ u : Fin 7 → Fin 2, if OMA.a207168_B t u ∧ OMA.a207168_T s t u then OMA.a207168_W2 OMA.a207168_B OMA.a207168_T n t u else 0) =
      ∑ j ∈ Finset.range 12, (OMA.a207168_M.getD (OMA.a207168_cls s t) []).getD (j) 0 * OMA.a207168_w n j
    rw [Finset.sum_congr rfl (fun u _ => show (if OMA.a207168_B t u ∧ OMA.a207168_T s t u then OMA.a207168_W2 OMA.a207168_B OMA.a207168_T n t u else 0) =
        (if OMA.a207168_B t u ∧ OMA.a207168_T s t u then OMA.a207168_w n (OMA.a207168_cls t u) else 0) from by
      by_cases h : OMA.a207168_B t u ∧ OMA.a207168_T s t u
      · rw [if_pos h, if_pos h, ih t u h.1]
      · rw [if_neg h, if_neg h])]
    refine (OMA.a207168_regroup Finset.univ (fun u : Fin 7 → Fin 2 => OMA.a207168_cls t u) (fun u => OMA.a207168_B t u ∧ OMA.a207168_T s t u) 12
      (fun u _ => OMA.a207168_cltT _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a207168_w n j)).trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [OMA.a207168_nb s t hb j (Finset.mem_range.mp hj)]

theorem OMA.a207168_tot (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 7 → Fin 2 // avoids x = true} =
      ∑ j ∈ Finset.range 12, OMA.a207168_sz.getD j 0 * OMA.a207168_w n j := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (OMA.a207168_good n)), OMA.a207168_bridge2 OMA.a207168_B OMA.a207168_T n]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
    show (if OMA.a207168_B s t then OMA.a207168_W2 OMA.a207168_B OMA.a207168_T n s t else 0) = (if OMA.a207168_B s t then OMA.a207168_w n (OMA.a207168_cls s t) else 0) from by
      by_cases h : OMA.a207168_B s t
      · rw [if_pos h, if_pos h, OMA.a207168_lump n s t h]
      · rw [if_neg h, if_neg h]))]
  refine ((Finset.sum_product' Finset.univ Finset.univ
    (fun s t : Fin 7 → Fin 2 => if OMA.a207168_B s t then OMA.a207168_w n (OMA.a207168_cls s t) else 0)).symm.trans ?_)
  refine (OMA.a207168_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 7 → Fin 2) × (Fin 7 → Fin 2) => OMA.a207168_cls p.1 p.2)
    (fun p => OMA.a207168_B p.1 p.2) 12 (fun p _ => OMA.a207168_cltT _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a207168_w n j)).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [OMA.a207168_szc j (Finset.mem_range.mp hj)]

set_option maxRecDepth 100000 in
theorem OMA.a207168_wstep (n i : ℕ) : OMA.a207168_w (n + 1) i =
    (OMA.a207168_M.getD (i) []).getD (0) 0 * OMA.a207168_w n 0 + (OMA.a207168_M.getD (i) []).getD (1) 0 * OMA.a207168_w n 1 + (OMA.a207168_M.getD (i) []).getD (2) 0 * OMA.a207168_w n 2 + (OMA.a207168_M.getD (i) []).getD (3) 0 * OMA.a207168_w n 3 + (OMA.a207168_M.getD (i) []).getD (4) 0 * OMA.a207168_w n 4 + (OMA.a207168_M.getD (i) []).getD (5) 0 * OMA.a207168_w n 5 + (OMA.a207168_M.getD (i) []).getD (6) 0 * OMA.a207168_w n 6 + (OMA.a207168_M.getD (i) []).getD (7) 0 * OMA.a207168_w n 7 + (OMA.a207168_M.getD (i) []).getD (8) 0 * OMA.a207168_w n 8 + (OMA.a207168_M.getD (i) []).getD (9) 0 * OMA.a207168_w n 9 + (OMA.a207168_M.getD (i) []).getD (10) 0 * OMA.a207168_w n 10 + (OMA.a207168_M.getD (i) []).getD (11) 0 * OMA.a207168_w n 11 := by
  rw [OMA.a207168_w]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

set_option maxRecDepth 100000 in
theorem OMA.a207168_totx (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 7 → Fin 2 // avoids x = true} =
      0 * OMA.a207168_w n 0 + 168 * OMA.a207168_w n 1 + 168 * OMA.a207168_w n 2 + 56 * OMA.a207168_w n 3 + 56 * OMA.a207168_w n 4 + 56 * OMA.a207168_w n 5 + 56 * OMA.a207168_w n 6 + 28 * OMA.a207168_w n 7 + 56 * OMA.a207168_w n 8 + 56 * OMA.a207168_w n 9 + 56 * OMA.a207168_w n 10 + 28 * OMA.a207168_w n 11 := by
  rw [OMA.a207168_tot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws0 (n : ℕ) : OMA.a207168_w (n + 1) 0 = 0 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws1 (n : ℕ) : OMA.a207168_w (n + 1) 1 = OMA.a207168_w n 1 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws2 (n : ℕ) : OMA.a207168_w (n + 1) 2 = OMA.a207168_w n 1 + OMA.a207168_w n 2 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws3 (n : ℕ) : OMA.a207168_w (n + 1) 3 = 2 * OMA.a207168_w n 1 + OMA.a207168_w n 3 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws4 (n : ℕ) : OMA.a207168_w (n + 1) 4 = 3 * OMA.a207168_w n 1 + OMA.a207168_w n 2 + OMA.a207168_w n 3 + OMA.a207168_w n 4 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws5 (n : ℕ) : OMA.a207168_w (n + 1) 5 = OMA.a207168_w n 1 + OMA.a207168_w n 2 + OMA.a207168_w n 5 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws6 (n : ℕ) : OMA.a207168_w (n + 1) 6 = OMA.a207168_w n 1 + 2 * OMA.a207168_w n 2 + OMA.a207168_w n 6 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws7 (n : ℕ) : OMA.a207168_w (n + 1) 7 = 3 * OMA.a207168_w n 1 + 2 * OMA.a207168_w n 2 + 2 * OMA.a207168_w n 3 + OMA.a207168_w n 7 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws8 (n : ℕ) : OMA.a207168_w (n + 1) 8 = 4 * OMA.a207168_w n 1 + 4 * OMA.a207168_w n 2 + 2 * OMA.a207168_w n 3 + OMA.a207168_w n 4 + OMA.a207168_w n 5 + OMA.a207168_w n 6 + OMA.a207168_w n 7 + OMA.a207168_w n 8 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws9 (n : ℕ) : OMA.a207168_w (n + 1) 9 = 2 * OMA.a207168_w n 1 + OMA.a207168_w n 2 + OMA.a207168_w n 9 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws10 (n : ℕ) : OMA.a207168_w (n + 1) 10 = OMA.a207168_w n 1 + 2 * OMA.a207168_w n 2 + OMA.a207168_w n 5 + OMA.a207168_w n 6 + OMA.a207168_w n 10 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_ws11 (n : ℕ) : OMA.a207168_w (n + 1) 11 = 6 * OMA.a207168_w n 1 + 6 * OMA.a207168_w n 2 + 2 * OMA.a207168_w n 3 + 2 * OMA.a207168_w n 4 + 2 * OMA.a207168_w n 5 + 2 * OMA.a207168_w n 6 + OMA.a207168_w n 7 + 2 * OMA.a207168_w n 8 + 2 * OMA.a207168_w n 9 + 2 * OMA.a207168_w n 10 + OMA.a207168_w n 11 := by
  rw [OMA.a207168_wstep]
  simp only [OMA.a207168_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

/-- Arrays counted by the classes of the first row; the argument is the number of steps. -/
def OMA.a207168_A (m : ℕ) : ℕ := 168 * OMA.a207168_w m 1 + 168 * OMA.a207168_w m 2 + 56 * OMA.a207168_w m 3 + 56 * OMA.a207168_w m 4 + 56 * OMA.a207168_w m 5 + 56 * OMA.a207168_w m 6 + 28 * OMA.a207168_w m 7 + 56 * OMA.a207168_w m 8 + 56 * OMA.a207168_w m 9 + 56 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11

/-- The count of the statement, as a natural number. -/
def OMA.a207168_an (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 7 → Fin 2)).filter (fun x => avoids x)).card

theorem OMA.a207168_arow (n : ℕ) : OMA.a207168_an (n + 2) = Nat.card {x : Fin (n + 2) → Fin 7 → Fin 2 // avoids x = true} := by
  unfold OMA.a207168_an
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem OMA.a207168_aA (n : ℕ) : OMA.a207168_an (n + 2) = OMA.a207168_A (n) := by
  show OMA.a207168_an (n + 2) = _
  rw [OMA.a207168_arow, OMA.a207168_totx]
  unfold OMA.a207168_A
  skip
  ring

theorem OMA.a207168_S0 (m : ℕ) : OMA.a207168_A m = 168 * OMA.a207168_w m 1 + 168 * OMA.a207168_w m 2 + 56 * OMA.a207168_w m 3 + 56 * OMA.a207168_w m 4 + 56 * OMA.a207168_w m 5 + 56 * OMA.a207168_w m 6 + 28 * OMA.a207168_w m 7 + 56 * OMA.a207168_w m 8 + 56 * OMA.a207168_w m 9 + 56 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := rfl

set_option maxRecDepth 100000 in
theorem OMA.a207168_S1 (m : ℕ) : OMA.a207168_A (m + 1) = 1372 * OMA.a207168_w m 1 + 1008 * OMA.a207168_w m 2 + 336 * OMA.a207168_w m 3 + 168 * OMA.a207168_w m 4 + 224 * OMA.a207168_w m 5 + 224 * OMA.a207168_w m 6 + 112 * OMA.a207168_w m 7 + 112 * OMA.a207168_w m 8 + 112 * OMA.a207168_w m 9 + 112 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := by
  rw [OMA.a207168_S0 (m + 1), OMA.a207168_ws1 m, OMA.a207168_ws2 m, OMA.a207168_ws3 m, OMA.a207168_ws4 m, OMA.a207168_ws5 m, OMA.a207168_ws6 m, OMA.a207168_ws7 m, OMA.a207168_ws8 m, OMA.a207168_ws9 m, OMA.a207168_ws10 m, OMA.a207168_ws11 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_S2 (m : ℕ) : OMA.a207168_A (m + 2) = 5292 * OMA.a207168_w m 1 + 3024 * OMA.a207168_w m 2 + 1008 * OMA.a207168_w m 3 + 336 * OMA.a207168_w m 4 + 504 * OMA.a207168_w m 5 + 504 * OMA.a207168_w m 6 + 252 * OMA.a207168_w m 7 + 168 * OMA.a207168_w m 8 + 168 * OMA.a207168_w m 9 + 168 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := by
  rw [show m + 2 = (m + 1) + 1 by ring, OMA.a207168_S1 (m + 1), OMA.a207168_ws1 m, OMA.a207168_ws2 m, OMA.a207168_ws3 m, OMA.a207168_ws4 m, OMA.a207168_ws5 m, OMA.a207168_ws6 m, OMA.a207168_ws7 m, OMA.a207168_ws8 m, OMA.a207168_ws9 m, OMA.a207168_ws10 m, OMA.a207168_ws11 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_S3 (m : ℕ) : OMA.a207168_A (m + 3) = 14448 * OMA.a207168_w m 1 + 6720 * OMA.a207168_w m 2 + 2240 * OMA.a207168_w m 3 + 560 * OMA.a207168_w m 4 + 896 * OMA.a207168_w m 5 + 896 * OMA.a207168_w m 6 + 448 * OMA.a207168_w m 7 + 224 * OMA.a207168_w m 8 + 224 * OMA.a207168_w m 9 + 224 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := by
  rw [show m + 3 = (m + 1) + 2 by ring, OMA.a207168_S2 (m + 1), OMA.a207168_ws1 m, OMA.a207168_ws2 m, OMA.a207168_ws3 m, OMA.a207168_ws4 m, OMA.a207168_ws5 m, OMA.a207168_ws6 m, OMA.a207168_ws7 m, OMA.a207168_ws8 m, OMA.a207168_ws9 m, OMA.a207168_ws10 m, OMA.a207168_ws11 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_S4 (m : ℕ) : OMA.a207168_A (m + 4) = 32200 * OMA.a207168_w m 1 + 12600 * OMA.a207168_w m 2 + 4200 * OMA.a207168_w m 3 + 840 * OMA.a207168_w m 4 + 1400 * OMA.a207168_w m 5 + 1400 * OMA.a207168_w m 6 + 700 * OMA.a207168_w m 7 + 280 * OMA.a207168_w m 8 + 280 * OMA.a207168_w m 9 + 280 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := by
  rw [show m + 4 = (m + 1) + 3 by ring, OMA.a207168_S3 (m + 1), OMA.a207168_ws1 m, OMA.a207168_ws2 m, OMA.a207168_ws3 m, OMA.a207168_ws4 m, OMA.a207168_ws5 m, OMA.a207168_ws6 m, OMA.a207168_ws7 m, OMA.a207168_ws8 m, OMA.a207168_ws9 m, OMA.a207168_ws10 m, OMA.a207168_ws11 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207168_S5 (m : ℕ) : OMA.a207168_A (m + 5) = 62748 * OMA.a207168_w m 1 + 21168 * OMA.a207168_w m 2 + 7056 * OMA.a207168_w m 3 + 1176 * OMA.a207168_w m 4 + 2016 * OMA.a207168_w m 5 + 2016 * OMA.a207168_w m 6 + 1008 * OMA.a207168_w m 7 + 336 * OMA.a207168_w m 8 + 336 * OMA.a207168_w m 9 + 336 * OMA.a207168_w m 10 + 28 * OMA.a207168_w m 11 := by
  rw [show m + 5 = (m + 1) + 4 by ring, OMA.a207168_S4 (m + 1), OMA.a207168_ws1 m, OMA.a207168_ws2 m, OMA.a207168_ws3 m, OMA.a207168_ws4 m, OMA.a207168_ws5 m, OMA.a207168_ws6 m, OMA.a207168_ws7 m, OMA.a207168_ws8 m, OMA.a207168_ws9 m, OMA.a207168_ws10 m, OMA.a207168_ws11 m]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.a207168_R0 (m : ℕ) : ((OMA.a207168_A (m + 5) : ℕ) : ℤ) =
    5 * ((OMA.a207168_A (m + 4) : ℕ) : ℤ) - 10 * ((OMA.a207168_A (m + 3) : ℕ) : ℤ) + 10 * ((OMA.a207168_A (m + 2) : ℕ) : ℤ) - 5 * ((OMA.a207168_A (m + 1) : ℕ) : ℤ) + ((OMA.a207168_A (m) : ℕ) : ℤ) + (0) := by
  rw [OMA.a207168_S5 m, OMA.a207168_S4 m, OMA.a207168_S3 m, OMA.a207168_S2 m, OMA.a207168_S1 m, OMA.a207168_S0 m]
  push_cast
  ring

theorem OMA.a207168_recA (m : ℕ) : ((OMA.a207168_A (m + 5) : ℕ) : ℤ) =
    5 * ((OMA.a207168_A (m + 4) : ℕ) : ℤ) - 10 * ((OMA.a207168_A (m + 3) : ℕ) : ℤ) + 10 * ((OMA.a207168_A (m + 2) : ℕ) : ℤ) - 5 * ((OMA.a207168_A (m + 1) : ℕ) : ℤ) + ((OMA.a207168_A (m) : ℕ) : ℤ) := by
  have h := OMA.a207168_R0 (m)
  linear_combination h

theorem OMA.a207168_reca (m : ℕ) : ((OMA.a207168_an (m + 7) : ℕ) : ℤ) =
    5 * ((OMA.a207168_an (m + 6) : ℕ) : ℤ) - 10 * ((OMA.a207168_an (m + 5) : ℕ) : ℤ) + 10 * ((OMA.a207168_an (m + 4) : ℕ) : ℤ) - 5 * ((OMA.a207168_an (m + 3) : ℕ) : ℤ) + ((OMA.a207168_an (m + 2) : ℕ) : ℤ) := by
  have e0 : OMA.a207168_an (m + 7) = OMA.a207168_A (m + 5) := by
    have h := OMA.a207168_aA (m + 5)
    rw [show m + 5 + 2 = m + 7 by ring] at h
    exact h
  have e1 : OMA.a207168_an (m + 6) = OMA.a207168_A (m + 4) := by
    have h := OMA.a207168_aA (m + 4)
    rw [show m + 4 + 2 = m + 6 by ring] at h
    exact h
  have e2 : OMA.a207168_an (m + 5) = OMA.a207168_A (m + 3) := by
    have h := OMA.a207168_aA (m + 3)
    rw [show m + 3 + 2 = m + 5 by ring] at h
    exact h
  have e3 : OMA.a207168_an (m + 4) = OMA.a207168_A (m + 2) := by
    have h := OMA.a207168_aA (m + 2)
    rw [show m + 2 + 2 = m + 4 by ring] at h
    exact h
  have e4 : OMA.a207168_an (m + 3) = OMA.a207168_A (m + 1) := by
    have h := OMA.a207168_aA (m + 1)
    rw [show m + 1 + 2 = m + 3 by ring] at h
    exact h
  have e5 : OMA.a207168_an (m + 2) = OMA.a207168_A (m) := by
    have h := OMA.a207168_aA (m)
    exact h
  have h := OMA.a207168_recA (m)
  rw [e0, e1, e2, e3, e4, e5]
  exact h

theorem OMA.a207168_good1 (x : Fin 1 → Fin 7 → Fin 2) : avoids x = true ↔ OMA.a207168_Row (x 0) := by
  unfold avoids
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, -⟩
    exact (OMA.a207168_avH x).mp hh 0
  · intro h
    refine ⟨(OMA.a207168_avH x).mpr (fun i => by rw [Fin.fin_one_eq_zero i]; exact h), ?_⟩
    intro i hi
    omega

set_option maxRecDepth 1000000 in
theorem OMA.a207168_lineT : (∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2, ∑ u6 : Fin 2, (if OMA.a207168_Row ![u0, u1, u2, u3, u4, u5, u6] then 1 else 0)) = 28 := by
  decide +kernel

theorem OMA.a207168_v1 : OMA.a207168_an 1 = 28 := by
  unfold OMA.a207168_an
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight OMA.a207168_good1),
    OMA.a207168_card1 (fun s : Fin 7 → Fin 2 => OMA.a207168_Row s), Finset.card_filter, OMA.a207168_sumT]
  exact OMA.a207168_lineT

theorem OMA.a207168_v2 : OMA.a207168_an 2 = 784 := by
  have h := OMA.a207168_aA 0
  rw [show 0 + 2 = 2 from rfl] at h
  rw [h]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a207168_v3 : OMA.a207168_an 3 = 3808 := by
  have h := OMA.a207168_aA 1
  rw [show 1 + 2 = 3 from rfl, show 1 = 0 + 1 from rfl, OMA.a207168_S1 0] at h
  rw [h]
  simp only [OMA.a207168_w]

set_option maxRecDepth 100000 in
theorem OMA.a207168_v4 : OMA.a207168_an 4 = 11452 := by
  have h := OMA.a207168_aA 2
  rw [show 2 + 2 = 4 from rfl, show 2 = 0 + 2 from rfl, OMA.a207168_S2 0] at h
  rw [h]
  simp only [OMA.a207168_w]

set_option maxRecDepth 100000 in
theorem OMA.a207168_v5 : OMA.a207168_an 5 = 26908 := by
  have h := OMA.a207168_aA 3
  rw [show 3 + 2 = 5 from rfl, show 3 = 0 + 3 from rfl, OMA.a207168_S3 0] at h
  rw [h]
  simp only [OMA.a207168_w]

set_option maxRecDepth 100000 in
theorem OMA.a207168_v6 : OMA.a207168_an 6 = 54208 := by
  have h := OMA.a207168_aA 4
  rw [show 4 + 2 = 6 from rfl, show 4 = 0 + 4 from rfl, OMA.a207168_S4 0] at h
  rw [h]
  simp only [OMA.a207168_w]

theorem OMA.a207168_recq (m : ℕ) : ((OMA.a207168_an (m + 7) : ℕ) : ℚ) =
    5 * ((OMA.a207168_an (m + 6) : ℕ) : ℚ) - 10 * ((OMA.a207168_an (m + 5) : ℕ) : ℚ) + 10 * ((OMA.a207168_an (m + 4) : ℕ) : ℚ) - 5 * ((OMA.a207168_an (m + 3) : ℕ) : ℚ) + ((OMA.a207168_an (m + 2) : ℕ) : ℚ) := by
  have h := OMA.a207168_reca (m)
  exact_mod_cast h

theorem OMA.a207168_ha (n : ℕ) : (a n : ℚ) = ((OMA.a207168_an n : ℕ) : ℚ) := by
  unfold a OMA.a207168_an
  exact Int.cast_natCast _

set_option maxHeartbeats 40000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a207168.main := by
  refine ⟨?_, ?_⟩
  · have e1 : (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (((1 - X) ^ 5) : ℚ⟦X⟧) : ℚ⟦X⟧) =
        C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 0) - C (5 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 1) + C (10 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 2) - C (10 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 3) + C (5 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 4) - C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 5) := by
      simp only [map_ofNat, map_one]
      ring
    have e2 : ((28 * X * (1 + 23 * X + 6 * X ^ 2 - X ^ 3 + X ^ 4)) : ℚ⟦X⟧) =
        C (28 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 1) + C (644 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 2) + C (168 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 3) - C (28 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 4) + C (28 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 5) := by
      simp only [map_ofNat, map_one]
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6]
    | 1 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | 2 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | 3 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | 4 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | 5 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | 6 => simp [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6] <;> norm_num
    | (m + 7) =>
      have s1 : m + 7 - 1 = m + 6 := by omega
      have s2 : m + 7 - 2 = m + 5 := by omega
      have s3 : m + 7 - 3 = m + 4 := by omega
      have s4 : m + 7 - 4 = m + 3 := by omega
      have s5 : m + 7 - 5 = m + 2 := by omega
      have c0 : (0 : ℕ) ≤ m + 7 := by omega
      have c1 : (1 : ℕ) ≤ m + 7 := by omega
      have c2 : (2 : ℕ) ≤ m + 7 := by omega
      have c3 : (3 : ℕ) ≤ m + 7 := by omega
      have c4 : (4 : ℕ) ≤ m + 7 := by omega
      have c5 : (5 : ℕ) ≤ m + 7 := by omega
      have z0 : ¬ (m + 7 < 1) := by omega
      have z1 : ¬ (m + 6 < 1) := by omega
      have z2 : ¬ (m + 5 < 1) := by omega
      have z3 : ¬ (m + 4 < 1) := by omega
      have z4 : ¬ (m + 3 < 1) := by omega
      have z5 : ¬ (m + 2 < 1) := by omega
      have y1 : ¬ (m + 7 - 1 = 0) := by omega
      have y2 : ¬ (m + 7 - 2 = 0) := by omega
      have y3 : ¬ (m + 7 - 3 = 0) := by omega
      have y4 : ¬ (m + 7 - 4 = 0) := by omega
      have y5 : ¬ (m + 7 - 5 = 0) := by omega
      have hr := OMA.a207168_recq m
      simp only [s1, s2, s3, s4, s5, c0, c1, c2, c3, c4, c5, z0, z1, z2, z3, z4, z5, y1, y2, y3, y4, y5, if_true, if_false, Nat.sub_zero, OMA.a207168_ha]
      first | linarith | (simp; linarith)
  · intro n hn
    rcases Nat.lt_or_ge n 7 with hlt | hge
    · interval_cases n
      · norm_num [OMA.a207168_ha, OMA.a207168_v1, OMA.a207168_v2, OMA.a207168_v3, OMA.a207168_v4, OMA.a207168_v5, OMA.a207168_v6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      have hr := OMA.a207168_recq m
      simp only [OMA.a207168_ha]
      linarith
