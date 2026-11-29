import OMAStatements.S_oeis_a208140
import Mathlib

open OMA.S_oeis_a208140

/-- Number of ways to continue a pair of rows `s`, `t` by `n` further rows. -/
def OMA.a208140_W2 {α : Type} [Fintype α] (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] : ℕ → α → α → ℕ
  | 0, _, _ => 1
  | n + 1, s, t => ∑ u : α, if B t u ∧ T s t u then OMA.a208140_W2 B T n t u else 0

/-- The chain conditions on an array with `n + 2` rows. -/
def OMA.a208140_C {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) : Prop :=
  (∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))

instance OMA.a208140_decC {α : Type} (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] (n : ℕ) (x : Fin (n + 2) → α) : Decidable (OMA.a208140_C B T n x) :=
  inferInstanceAs (Decidable ((∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))))

theorem OMA.a208140_Ccons {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (a : α)
    (y : Fin (n + 2) → α) :
    OMA.a208140_C B T (n + 1) (Fin.cons a y) ↔ B a (y 0) ∧ T a (y 0) (y 1) ∧ OMA.a208140_C B T n y := by
  unfold OMA.a208140_C
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ (P := fun i : Fin (n + 1) =>
    T ((Fin.cons a y : Fin (n + 3) → α) i.castSucc.castSucc) ((Fin.cons a y : Fin (n + 3) → α) i.succ.castSucc)
      ((Fin.cons a y : Fin (n + 3) → α) i.succ.succ))]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.succ_zero_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem OMA.a208140_V2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    ∀ s t : α, (∑ x : Fin (n + 2) → α,
      (if x 0 = s ∧ x 1 = t ∧ OMA.a208140_C B T n x then 1 else 0)) =
        if B s t then OMA.a208140_W2 B T n s t else 0 := by
  induction n with
  | zero =>
    intro s t
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 => α))
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a208140_C B T 0 x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin 2 → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin 2 → α) 1 = t ∧
          OMA.a208140_C B T 0 (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        unfold OMA.a208140_C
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
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) ∧ T p.1 (p.2 0) (p.2 1) ∧ OMA.a208140_C B T n p.2 then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a208140_C B T (n + 1) x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 3) → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = t ∧
          OMA.a208140_C B T (n + 1) (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        have e1 : (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = p.2 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [e1, Fin.cons_zero, OMA.a208140_Ccons])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · dsimp only
      by_cases hb : B s t
      · rw [if_pos hb]
        show _ = ∑ u : α, if B t u ∧ T s t u then OMA.a208140_W2 B T n t u else 0
        have h2 : ∀ u : α, (if B t u ∧ T s t u then OMA.a208140_W2 B T n t u else 0) =
            ∑ y : Fin (n + 2) → α,
              (if y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a208140_C B T n y then 1 else 0) := by
          intro u
          by_cases ht : T s t u
          · rw [← Finset.sum_congr rfl (fun y _ => (if_congr (show (y 0 = t ∧ y 1 = u ∧ OMA.a208140_C B T n y) ↔
                (y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a208140_C B T n y) from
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
theorem OMA.a208140_bridge2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    Nat.card {x : Fin (n + 2) → α // OMA.a208140_C B T n x} =
      ∑ s : α, ∑ t : α, if B s t then OMA.a208140_W2 B T n s t else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h : ∀ x : Fin (n + 2) → α, (if OMA.a208140_C B T n x then 1 else 0) =
      ∑ s : α, ∑ t : α, if x 0 = s ∧ x 1 = t ∧ OMA.a208140_C B T n x then 1 else 0 := by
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
  exact OMA.a208140_V2 B T n s t

theorem OMA.a208140_adj2 {α : Type} (P : α → α → Prop) (n : ℕ) (x : Fin (n + 1) → α) :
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

theorem OMA.a208140_adj3 {α : Type} (Q : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) :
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

theorem OMA.a208140_card1 {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : Fin 1 → α // P (x 0)} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun x => rfl)

/-- Uniqueness of the digits in base `2 ^ 32`. -/
theorem OMA.a208140_dig (k : ℕ) : ∀ (c m : ℕ → ℕ), (∀ j, j < k → c j < 4294967296) → (∀ j, j < k → m j < 4294967296) →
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
theorem OMA.a208140_regroup {β : Type} (S : Finset β) (g : β → ℕ) (p : β → Prop) [DecidablePred p] (k : ℕ)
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
def OMA.a208140_g (u : Fin 6 → Fin 2) (j : ℕ) : ℕ := if h : j < 6 then (u ⟨j, h⟩ : ℕ) else 0

/-- A row avoids the two horizontal patterns. -/
def OMA.a208140_Row (u : Fin 6 → Fin 2) : Prop :=
  ∀ j < 6 - 2, (OMA.a208140_g u j, OMA.a208140_g u (j + 1), OMA.a208140_g u (j + 2)) ≠ (0, 0, 1) ∧ (OMA.a208140_g u j, OMA.a208140_g u (j + 1), OMA.a208140_g u (j + 2)) ≠ (0, 1, 1)

/-- Three consecutive rows avoid the two vertical patterns in every column. -/
def OMA.a208140_T (u v w : Fin 6 → Fin 2) : Prop :=
  ∀ j < 6, (OMA.a208140_g u j, OMA.a208140_g v j, OMA.a208140_g w j) ≠ (0, 0, 1) ∧ (OMA.a208140_g u j, OMA.a208140_g v j, OMA.a208140_g w j) ≠ (1, 0, 1)

instance OMA.a208140_dRow (u : Fin 6 → Fin 2) : Decidable (OMA.a208140_Row u) :=
  inferInstanceAs (Decidable (∀ j < 6 - 2, (OMA.a208140_g u j, OMA.a208140_g u (j + 1), OMA.a208140_g u (j + 2)) ≠ (0, 0, 1) ∧ (OMA.a208140_g u j, OMA.a208140_g u (j + 1), OMA.a208140_g u (j + 2)) ≠ (0, 1, 1)))

instance OMA.a208140_dT (u v w : Fin 6 → Fin 2) : Decidable (OMA.a208140_T u v w) :=
  inferInstanceAs (Decidable (∀ j < 6, (OMA.a208140_g u j, OMA.a208140_g v j, OMA.a208140_g w j) ≠ (0, 0, 1) ∧ (OMA.a208140_g u j, OMA.a208140_g v j, OMA.a208140_g w j) ≠ (1, 0, 1)))

/-- Compatibility of two consecutive rows (with the row conditions). -/
abbrev OMA.a208140_B (u v : Fin 6 → Fin 2) : Prop := OMA.a208140_Row u ∧ OMA.a208140_Row v

theorem OMA.a208140_hget {L : ℕ} (x : Fin L → Fin 6 → Fin 2) (i : Fin L) (j : ℕ) : get x i.val j = OMA.a208140_g (x i) j := by
  unfold OMA.S_oeis_a208140.get OMA.a208140_g
  by_cases hj : j < 6
  · rw [dif_pos ⟨i.isLt, hj⟩, dif_pos hj]
  · rw [dif_neg (fun h => hj h.2), dif_neg hj]

theorem OMA.a208140_avH {L : ℕ} (x : Fin L → Fin 6 → Fin 2) :
    (∀ i < L, ∀ j < 6 - 2, (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 0, 1) ∧ (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 1, 1)) ↔ ∀ i : Fin L, OMA.a208140_Row (x i) := by
  constructor
  · intro h i j hj
    have h1 := h i.val i.isLt j hj
    rw [OMA.a208140_hget x i j, OMA.a208140_hget x i (j + 1), OMA.a208140_hget x i (j + 2)] at h1
    exact h1
  · intro h i hi j hj
    have h1 := h ⟨i, hi⟩ j hj
    have e : ∀ j, get x i j = OMA.a208140_g (x ⟨i, hi⟩) j := fun j => OMA.a208140_hget x ⟨i, hi⟩ j
    rw [e j, e (j + 1), e (j + 2)]
    exact h1

theorem OMA.a208140_avV (n : ℕ) (x : Fin (n + 2) → Fin 6 → Fin 2) :
    (∀ i < n + 2 - 2, ∀ j < 6, (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (0, 0, 1) ∧ (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (1, 0, 1)) ↔
      ∀ i : Fin n, OMA.a208140_T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) := by
  constructor
  · intro h i j hj
    have h1 := h i.val (by have := i.isLt; omega) j hj
    have e0 := OMA.a208140_hget x i.castSucc.castSucc j
    have e1 := OMA.a208140_hget x i.succ.castSucc j
    have e2 := OMA.a208140_hget x i.succ.succ j
    rw [show (i.castSucc.castSucc : Fin (n + 2)).val = i.val by simp] at e0
    rw [show (i.succ.castSucc : Fin (n + 2)).val = i.val + 1 by simp] at e1
    rw [show (i.succ.succ : Fin (n + 2)).val = i.val + 2 by simp <;> omega] at e2
    rw [e0, e1, e2] at h1
    exact h1
  · intro h i hi j hj
    have hi' : i < n := by omega
    have h1 := h ⟨i, hi'⟩ j hj
    have e0 := OMA.a208140_hget x (⟨i, hi'⟩ : Fin n).castSucc.castSucc j
    have e1 := OMA.a208140_hget x (⟨i, hi'⟩ : Fin n).succ.castSucc j
    have e2 := OMA.a208140_hget x (⟨i, hi'⟩ : Fin n).succ.succ j
    rw [show ((⟨i, hi'⟩ : Fin n).castSucc.castSucc : Fin (n + 2)).val = i by simp] at e0
    rw [show ((⟨i, hi'⟩ : Fin n).succ.castSucc : Fin (n + 2)).val = i + 1 by simp] at e1
    rw [show ((⟨i, hi'⟩ : Fin n).succ.succ : Fin (n + 2)).val = i + 2 by simp <;> omega] at e2
    rw [e0, e1, e2]
    exact h1

theorem OMA.a208140_good (n : ℕ) (x : Fin (n + 2) → Fin 6 → Fin 2) :
    avoids x = true ↔ OMA.a208140_C OMA.a208140_B OMA.a208140_T n x := by
  unfold avoids OMA.a208140_C
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, hv⟩
    have hh' := (OMA.a208140_avH x).mp hh
    exact ⟨fun i => ⟨hh' _, hh' _⟩, (OMA.a208140_avV n x).mp hv⟩
  · rintro ⟨hb, hv⟩
    refine ⟨(OMA.a208140_avH x).mpr ?_, (OMA.a208140_avV n x).mpr hv⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := (hb 0).1
      simpa using h0
    · exact (hb j).2

/-- Bit tables of the compatible pairs of rows, one number per first row. -/
def OMA.a208140_tBL : List ℕ := [0xf531050100310001, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf531050100310001, 0x0, 0x0, 0x0, 0xf531050100310001, 0xf531050100310001, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf531050100310001, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf531050100310001, 0x0, 0xf531050100310001, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf531050100310001, 0x0, 0x0, 0x0, 0xf531050100310001, 0xf531050100310001, 0x0, 0x0, 0xf531050100310001, 0x0, 0xf531050100310001, 0x0, 0xf531050100310001, 0xf531050100310001, 0xf531050100310001, 0xf531050100310001]

/-- Tables of the classes of the pairs of rows, one number per first row, eight bits per second row. -/
def OMA.a208140_ctL : List ℕ := [0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100, 0xa090908010701060101070601010105010101010104010301010101010101020101010101010101010104030101010201010101010101010101010101010100]

/-- The class of a pair of consecutive rows. -/
def OMA.a208140_clsT (v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 : Fin 2) : ℕ :=
  (OMA.a208140_ctL.getD ((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) 0 >>> (8 * ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val))) % 256

def OMA.a208140_cls (s t : Fin 6 → Fin 2) : ℕ :=
  OMA.a208140_clsT (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)

def OMA.a208140_M : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 2, 1, 0, 1, 1, 0, 0, 0, 0], [1, 0, 2, 1, 1, 1, 1, 1, 0, 0, 0], [1, 0, 2, 2, 0, 1, 2, 0, 1, 0, 0], [1, 0, 2, 2, 1, 1, 2, 1, 1, 1, 0], [1, 0, 2, 2, 2, 1, 2, 2, 1, 2, 1]]

def OMA.a208140_sz : List ℕ := [16, 0, 32, 32, 32, 16, 32, 32, 16, 32, 16]

def OMA.a208140_e (α : Type) : (Fin 6 → α) ≃ α × α × α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3, f 4, f 5)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem OMA.a208140_eta (s : Fin 6 → Fin 2) : s = ![s 0, s 1, s 2, s 3, s 4, s 5] := by
  funext i
  fin_cases i <;> rfl

theorem OMA.a208140_sumT (F : (Fin 6 → Fin 2) → ℕ) :
    (∑ t : Fin 6 → Fin 2, F t) = ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2, F ![u0, u1, u2, u3, u4, u5] := by
  rw [← Fintype.sum_equiv (OMA.a208140_e (Fin 2)).symm
    (fun p => F ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]) F (fun p => rfl)]
  simp only [Fintype.sum_prod_type]

set_option maxRecDepth 1000000 in
theorem OMA.a208140_hB : ∀ v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 : Fin 2,
    OMA.a208140_B ![v0, v1, v2, v3, v4, v5] ![u0, u1, u2, u3, u4, u5] ↔ Nat.testBit (OMA.a208140_tBL.getD ((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_cltT : ∀ v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 : Fin 2, OMA.a208140_clsT v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 < 11 := by
  decide +kernel

/-- For each class, its row of the class matrix as one number in base `2 ^ 32`. -/
def OMA.a208140_R : List ℕ := [0x1, 0x0, 0x10000000000000001, 0x1000000010000000000000001, 0x100000001000000010000000000000001, 0x10000000000000000000000020000000000000001, 0x1000000010000000000000001000000020000000000000001, 0x100000001000000010000000100000001000000020000000000000001, 0x10000000000000002000000010000000000000002000000020000000000000001, 0x1000000010000000100000002000000010000000100000002000000020000000000000001, 0x100000002000000010000000200000002000000010000000200000002000000020000000000000001]

def OMA.a208140_SZ : ℕ := 0x1000000020000000100000002000000020000000100000002000000020000000200000000000000010

set_option maxRecDepth 1000000 in
theorem OMA.a208140_hR : ∀ c : Fin 11, OMA.a208140_R.getD c.val 0 =
    ∑ j ∈ Finset.range 11, (OMA.a208140_M.getD (c.val) []).getD (j) 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_hMlt : ∀ c j : Fin 11, (OMA.a208140_M.getD (c.val) []).getD (j.val) 0 < 4294967296 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_hSZ : OMA.a208140_SZ = ∑ j ∈ Finset.range 11, OMA.a208140_sz.getD j 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_hszlt : ∀ j : Fin 11, OMA.a208140_sz.getD j.val 0 < 4294967296 := by
  decide +kernel

theorem OMA.a208140_cardA : Fintype.card (Fin 6 → Fin 2) = 64 := by
  simp

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE000111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE001111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE010111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE011111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE100111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE101111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE110111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111000 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111001 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111010 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111011 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111100 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111101 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111110 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a208140_nbE111111 : ∀ u0 u1 u2 u3 u4 u5 : Fin 2, Nat.testBit (OMA.a208140_tBL.getD (((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2, ∑ w5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) 0) ((((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) * 2 + w5.val) = true ∧ OMA.a208140_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4, u5] ![w0, w1, w2, w3, w4, w5] then 4294967296 ^ (OMA.a208140_clsT u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5) else 0)) =
      OMA.a208140_R.getD (OMA.a208140_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4 u5) 0 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a208140_nbE (s t : Fin 6 → Fin 2) (hb : OMA.a208140_B s t) :
    (∑ u : Fin 6 → Fin 2, if OMA.a208140_B t u ∧ OMA.a208140_T s t u then 4294967296 ^ (OMA.a208140_cls t u) else 0) =
      OMA.a208140_R.getD (OMA.a208140_cls s t) 0 := by
  rw [OMA.a208140_sumT]
  rw [OMA.a208140_eta s, OMA.a208140_eta t] at hb ⊢
  simp (maxSteps := 100000000) only [OMA.a208140_hB] at hb ⊢
  have h000000 := OMA.a208140_nbE000000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000001 := OMA.a208140_nbE000001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000010 := OMA.a208140_nbE000010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000011 := OMA.a208140_nbE000011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000100 := OMA.a208140_nbE000100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000101 := OMA.a208140_nbE000101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000110 := OMA.a208140_nbE000110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h000111 := OMA.a208140_nbE000111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001000 := OMA.a208140_nbE001000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001001 := OMA.a208140_nbE001001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001010 := OMA.a208140_nbE001010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001011 := OMA.a208140_nbE001011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001100 := OMA.a208140_nbE001100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001101 := OMA.a208140_nbE001101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001110 := OMA.a208140_nbE001110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h001111 := OMA.a208140_nbE001111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010000 := OMA.a208140_nbE010000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010001 := OMA.a208140_nbE010001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010010 := OMA.a208140_nbE010010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010011 := OMA.a208140_nbE010011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010100 := OMA.a208140_nbE010100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010101 := OMA.a208140_nbE010101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010110 := OMA.a208140_nbE010110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h010111 := OMA.a208140_nbE010111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011000 := OMA.a208140_nbE011000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011001 := OMA.a208140_nbE011001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011010 := OMA.a208140_nbE011010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011011 := OMA.a208140_nbE011011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011100 := OMA.a208140_nbE011100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011101 := OMA.a208140_nbE011101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011110 := OMA.a208140_nbE011110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h011111 := OMA.a208140_nbE011111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100000 := OMA.a208140_nbE100000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100001 := OMA.a208140_nbE100001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100010 := OMA.a208140_nbE100010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100011 := OMA.a208140_nbE100011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100100 := OMA.a208140_nbE100100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100101 := OMA.a208140_nbE100101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100110 := OMA.a208140_nbE100110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h100111 := OMA.a208140_nbE100111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101000 := OMA.a208140_nbE101000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101001 := OMA.a208140_nbE101001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101010 := OMA.a208140_nbE101010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101011 := OMA.a208140_nbE101011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101100 := OMA.a208140_nbE101100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101101 := OMA.a208140_nbE101101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101110 := OMA.a208140_nbE101110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h101111 := OMA.a208140_nbE101111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110000 := OMA.a208140_nbE110000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110001 := OMA.a208140_nbE110001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110010 := OMA.a208140_nbE110010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110011 := OMA.a208140_nbE110011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110100 := OMA.a208140_nbE110100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110101 := OMA.a208140_nbE110101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110110 := OMA.a208140_nbE110110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h110111 := OMA.a208140_nbE110111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111000 := OMA.a208140_nbE111000 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111001 := OMA.a208140_nbE111001 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111010 := OMA.a208140_nbE111010 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111011 := OMA.a208140_nbE111011 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111100 := OMA.a208140_nbE111100 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111101 := OMA.a208140_nbE111101 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111110 := OMA.a208140_nbE111110 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  have h111111 := OMA.a208140_nbE111111 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  generalize t 0 = b0 at *
  generalize t 1 = b1 at *
  generalize t 2 = b2 at *
  generalize t 3 = b3 at *
  generalize t 4 = b4 at *
  generalize t 5 = b5 at *
  generalize hs0 : s 0 = a0 at *
  generalize hs1 : s 1 = a1 at *
  generalize hs2 : s 2 = a2 at *
  generalize hs3 : s 3 = a3 at *
  generalize hs4 : s 4 = a4 at *
  generalize hs5 : s 5 = a5 at *
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;> fin_cases a5
  · exact h000000 hb
  · exact h000001 hb
  · exact h000010 hb
  · exact h000011 hb
  · exact h000100 hb
  · exact h000101 hb
  · exact h000110 hb
  · exact h000111 hb
  · exact h001000 hb
  · exact h001001 hb
  · exact h001010 hb
  · exact h001011 hb
  · exact h001100 hb
  · exact h001101 hb
  · exact h001110 hb
  · exact h001111 hb
  · exact h010000 hb
  · exact h010001 hb
  · exact h010010 hb
  · exact h010011 hb
  · exact h010100 hb
  · exact h010101 hb
  · exact h010110 hb
  · exact h010111 hb
  · exact h011000 hb
  · exact h011001 hb
  · exact h011010 hb
  · exact h011011 hb
  · exact h011100 hb
  · exact h011101 hb
  · exact h011110 hb
  · exact h011111 hb
  · exact h100000 hb
  · exact h100001 hb
  · exact h100010 hb
  · exact h100011 hb
  · exact h100100 hb
  · exact h100101 hb
  · exact h100110 hb
  · exact h100111 hb
  · exact h101000 hb
  · exact h101001 hb
  · exact h101010 hb
  · exact h101011 hb
  · exact h101100 hb
  · exact h101101 hb
  · exact h101110 hb
  · exact h101111 hb
  · exact h110000 hb
  · exact h110001 hb
  · exact h110010 hb
  · exact h110011 hb
  · exact h110100 hb
  · exact h110101 hb
  · exact h110110 hb
  · exact h110111 hb
  · exact h111000 hb
  · exact h111001 hb
  · exact h111010 hb
  · exact h111011 hb
  · exact h111100 hb
  · exact h111101 hb
  · exact h111110 hb
  · exact h111111 hb

theorem OMA.a208140_nb (s t : Fin 6 → Fin 2) (hb : OMA.a208140_B s t) (j : ℕ) (hj : j < 11) :
    (Finset.univ.filter (fun u : Fin 6 → Fin 2 => OMA.a208140_cls t u = j ∧ (OMA.a208140_B t u ∧ OMA.a208140_T s t u))).card =
      (OMA.a208140_M.getD (OMA.a208140_cls s t) []).getD (j) 0 := by
  have hc : OMA.a208140_cls s t < 11 := OMA.a208140_cltT _ _ _ _ _ _ _ _ _ _ _ _
  refine OMA.a208140_dig 11
    (fun j => (Finset.univ.filter (fun u : Fin 6 → Fin 2 => OMA.a208140_cls t u = j ∧ (OMA.a208140_B t u ∧ OMA.a208140_T s t u))).card)
    (fun j => (OMA.a208140_M.getD (OMA.a208140_cls s t) []).getD (j) 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_le_univ _) (by rw [OMA.a208140_cardA]; norm_num)
  · intro j hj'
    exact OMA.a208140_hMlt ⟨_, hc⟩ ⟨j, hj'⟩
  · exact (OMA.a208140_regroup Finset.univ (fun u : Fin 6 → Fin 2 => OMA.a208140_cls t u) (fun u => OMA.a208140_B t u ∧ OMA.a208140_T s t u) 11
      (fun u _ => OMA.a208140_cltT _ _ _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      ((OMA.a208140_nbE s t hb).trans (OMA.a208140_hR ⟨_, hc⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.a208140_szET :
    (∑ v0 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2, ∑ v3 : Fin 2, ∑ v4 : Fin 2, ∑ v5 : Fin 2, ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2,
      (if Nat.testBit (OMA.a208140_tBL.getD ((((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) * 2 + v5.val) 0) ((((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) * 2 + u5.val) = true then 4294967296 ^ (OMA.a208140_clsT v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5) else 0)) = OMA.a208140_SZ := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a208140_szE :
    (∑ s : Fin 6 → Fin 2, ∑ t : Fin 6 → Fin 2, if OMA.a208140_B s t then 4294967296 ^ (OMA.a208140_cls s t) else 0) = OMA.a208140_SZ := by
  rw [OMA.a208140_sumT]
  simp (maxSteps := 100000000) only [OMA.a208140_sumT]
  have h := OMA.a208140_szET
  simp (maxSteps := 100000000) only [← OMA.a208140_hB] at h
  exact h

theorem OMA.a208140_szc (j : ℕ) (hj : j < 11) :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2) => OMA.a208140_cls p.1 p.2 = j ∧ OMA.a208140_B p.1 p.2)).card = OMA.a208140_sz.getD j 0 := by
  refine OMA.a208140_dig 11
    (fun j => ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2) => OMA.a208140_cls p.1 p.2 = j ∧ OMA.a208140_B p.1 p.2)).card)
    (fun j => OMA.a208140_sz.getD j 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_filter_le _ _)
      (by rw [Finset.card_product, Finset.card_univ, OMA.a208140_cardA]; norm_num)
  · intro j hj'
    exact OMA.a208140_hszlt ⟨j, hj'⟩
  · exact (OMA.a208140_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2) => OMA.a208140_cls p.1 p.2)
      (fun p => OMA.a208140_B p.1 p.2) 11 (fun p _ => OMA.a208140_cltT _ _ _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      (((Finset.sum_product' Finset.univ Finset.univ
        (fun s t : Fin 6 → Fin 2 => if OMA.a208140_B s t then 4294967296 ^ (OMA.a208140_cls s t) else 0)).trans OMA.a208140_szE).trans
        OMA.a208140_hSZ)

def OMA.a208140_w : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => ∑ j ∈ Finset.range 11, (OMA.a208140_M.getD (i) []).getD (j) 0 * OMA.a208140_w n j

theorem OMA.a208140_lump (n : ℕ) : ∀ s t : Fin 6 → Fin 2, OMA.a208140_B s t →
    OMA.a208140_W2 OMA.a208140_B OMA.a208140_T n s t = OMA.a208140_w n (OMA.a208140_cls s t) := by
  induction n with
  | zero => intro s t _; rfl
  | succ n ih =>
    intro s t hb
    show (∑ u : Fin 6 → Fin 2, if OMA.a208140_B t u ∧ OMA.a208140_T s t u then OMA.a208140_W2 OMA.a208140_B OMA.a208140_T n t u else 0) =
      ∑ j ∈ Finset.range 11, (OMA.a208140_M.getD (OMA.a208140_cls s t) []).getD (j) 0 * OMA.a208140_w n j
    rw [Finset.sum_congr rfl (fun u _ => show (if OMA.a208140_B t u ∧ OMA.a208140_T s t u then OMA.a208140_W2 OMA.a208140_B OMA.a208140_T n t u else 0) =
        (if OMA.a208140_B t u ∧ OMA.a208140_T s t u then OMA.a208140_w n (OMA.a208140_cls t u) else 0) from by
      by_cases h : OMA.a208140_B t u ∧ OMA.a208140_T s t u
      · rw [if_pos h, if_pos h, ih t u h.1]
      · rw [if_neg h, if_neg h])]
    refine (OMA.a208140_regroup Finset.univ (fun u : Fin 6 → Fin 2 => OMA.a208140_cls t u) (fun u => OMA.a208140_B t u ∧ OMA.a208140_T s t u) 11
      (fun u _ => OMA.a208140_cltT _ _ _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a208140_w n j)).trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [OMA.a208140_nb s t hb j (Finset.mem_range.mp hj)]

theorem OMA.a208140_tot (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 6 → Fin 2 // avoids x = true} =
      ∑ j ∈ Finset.range 11, OMA.a208140_sz.getD j 0 * OMA.a208140_w n j := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (OMA.a208140_good n)), OMA.a208140_bridge2 OMA.a208140_B OMA.a208140_T n]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
    show (if OMA.a208140_B s t then OMA.a208140_W2 OMA.a208140_B OMA.a208140_T n s t else 0) = (if OMA.a208140_B s t then OMA.a208140_w n (OMA.a208140_cls s t) else 0) from by
      by_cases h : OMA.a208140_B s t
      · rw [if_pos h, if_pos h, OMA.a208140_lump n s t h]
      · rw [if_neg h, if_neg h]))]
  refine ((Finset.sum_product' Finset.univ Finset.univ
    (fun s t : Fin 6 → Fin 2 => if OMA.a208140_B s t then OMA.a208140_w n (OMA.a208140_cls s t) else 0)).symm.trans ?_)
  refine (OMA.a208140_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2) => OMA.a208140_cls p.1 p.2)
    (fun p => OMA.a208140_B p.1 p.2) 11 (fun p _ => OMA.a208140_cltT _ _ _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a208140_w n j)).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [OMA.a208140_szc j (Finset.mem_range.mp hj)]

set_option maxRecDepth 100000 in
theorem OMA.a208140_wstep (n i : ℕ) : OMA.a208140_w (n + 1) i =
    (OMA.a208140_M.getD (i) []).getD (0) 0 * OMA.a208140_w n 0 + (OMA.a208140_M.getD (i) []).getD (1) 0 * OMA.a208140_w n 1 + (OMA.a208140_M.getD (i) []).getD (2) 0 * OMA.a208140_w n 2 + (OMA.a208140_M.getD (i) []).getD (3) 0 * OMA.a208140_w n 3 + (OMA.a208140_M.getD (i) []).getD (4) 0 * OMA.a208140_w n 4 + (OMA.a208140_M.getD (i) []).getD (5) 0 * OMA.a208140_w n 5 + (OMA.a208140_M.getD (i) []).getD (6) 0 * OMA.a208140_w n 6 + (OMA.a208140_M.getD (i) []).getD (7) 0 * OMA.a208140_w n 7 + (OMA.a208140_M.getD (i) []).getD (8) 0 * OMA.a208140_w n 8 + (OMA.a208140_M.getD (i) []).getD (9) 0 * OMA.a208140_w n 9 + (OMA.a208140_M.getD (i) []).getD (10) 0 * OMA.a208140_w n 10 := by
  rw [OMA.a208140_w]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

set_option maxRecDepth 100000 in
theorem OMA.a208140_totx (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 6 → Fin 2 // avoids x = true} =
      16 * OMA.a208140_w n 0 + 0 * OMA.a208140_w n 1 + 32 * OMA.a208140_w n 2 + 32 * OMA.a208140_w n 3 + 32 * OMA.a208140_w n 4 + 16 * OMA.a208140_w n 5 + 32 * OMA.a208140_w n 6 + 32 * OMA.a208140_w n 7 + 16 * OMA.a208140_w n 8 + 32 * OMA.a208140_w n 9 + 16 * OMA.a208140_w n 10 := by
  rw [OMA.a208140_tot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws0 (n : ℕ) : OMA.a208140_w (n + 1) 0 = OMA.a208140_w n 0 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws1 (n : ℕ) : OMA.a208140_w (n + 1) 1 = 0 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws2 (n : ℕ) : OMA.a208140_w (n + 1) 2 = OMA.a208140_w n 0 + OMA.a208140_w n 2 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws3 (n : ℕ) : OMA.a208140_w (n + 1) 3 = OMA.a208140_w n 0 + OMA.a208140_w n 2 + OMA.a208140_w n 3 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws4 (n : ℕ) : OMA.a208140_w (n + 1) 4 = OMA.a208140_w n 0 + OMA.a208140_w n 2 + OMA.a208140_w n 3 + OMA.a208140_w n 4 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws5 (n : ℕ) : OMA.a208140_w (n + 1) 5 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + OMA.a208140_w n 5 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws6 (n : ℕ) : OMA.a208140_w (n + 1) 6 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + OMA.a208140_w n 3 + OMA.a208140_w n 5 + OMA.a208140_w n 6 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws7 (n : ℕ) : OMA.a208140_w (n + 1) 7 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + OMA.a208140_w n 3 + OMA.a208140_w n 4 + OMA.a208140_w n 5 + OMA.a208140_w n 6 + OMA.a208140_w n 7 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws8 (n : ℕ) : OMA.a208140_w (n + 1) 8 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + 2 * OMA.a208140_w n 3 + OMA.a208140_w n 5 + 2 * OMA.a208140_w n 6 + OMA.a208140_w n 8 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws9 (n : ℕ) : OMA.a208140_w (n + 1) 9 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + 2 * OMA.a208140_w n 3 + OMA.a208140_w n 4 + OMA.a208140_w n 5 + 2 * OMA.a208140_w n 6 + OMA.a208140_w n 7 + OMA.a208140_w n 8 + OMA.a208140_w n 9 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_ws10 (n : ℕ) : OMA.a208140_w (n + 1) 10 = OMA.a208140_w n 0 + 2 * OMA.a208140_w n 2 + 2 * OMA.a208140_w n 3 + 2 * OMA.a208140_w n 4 + OMA.a208140_w n 5 + 2 * OMA.a208140_w n 6 + 2 * OMA.a208140_w n 7 + OMA.a208140_w n 8 + 2 * OMA.a208140_w n 9 + OMA.a208140_w n 10 := by
  rw [OMA.a208140_wstep]
  simp only [OMA.a208140_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

/-- Arrays counted by the classes of the first row; the argument is the number of steps. -/
def OMA.a208140_A (m : ℕ) : ℕ := 16 * OMA.a208140_w m 0 + 32 * OMA.a208140_w m 2 + 32 * OMA.a208140_w m 3 + 32 * OMA.a208140_w m 4 + 16 * OMA.a208140_w m 5 + 32 * OMA.a208140_w m 6 + 32 * OMA.a208140_w m 7 + 16 * OMA.a208140_w m 8 + 32 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10

/-- The count of the statement, as a natural number. -/
def OMA.a208140_an (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 6 → Fin 2)).filter (fun x => avoids x)).card

theorem OMA.a208140_arow (n : ℕ) : OMA.a208140_an (n + 2) = Nat.card {x : Fin (n + 2) → Fin 6 → Fin 2 // avoids x = true} := by
  unfold OMA.a208140_an
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem OMA.a208140_aA (n : ℕ) : OMA.a208140_an (n + 2) = OMA.a208140_A (n) := by
  show OMA.a208140_an (n + 2) = _
  rw [OMA.a208140_arow, OMA.a208140_totx]
  unfold OMA.a208140_A
  skip
  ring

theorem OMA.a208140_S0 (m : ℕ) : OMA.a208140_A m = 16 * OMA.a208140_w m 0 + 32 * OMA.a208140_w m 2 + 32 * OMA.a208140_w m 3 + 32 * OMA.a208140_w m 4 + 16 * OMA.a208140_w m 5 + 32 * OMA.a208140_w m 6 + 32 * OMA.a208140_w m 7 + 16 * OMA.a208140_w m 8 + 32 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := rfl

set_option maxRecDepth 100000 in
theorem OMA.a208140_S1 (m : ℕ) : OMA.a208140_A (m + 1) = 256 * OMA.a208140_w m 0 + 384 * OMA.a208140_w m 2 + 256 * OMA.a208140_w m 3 + 128 * OMA.a208140_w m 4 + 144 * OMA.a208140_w m 5 + 192 * OMA.a208140_w m 6 + 96 * OMA.a208140_w m 7 + 64 * OMA.a208140_w m 8 + 64 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [OMA.a208140_S0 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S2 (m : ℕ) : OMA.a208140_A (m + 2) = 1600 * OMA.a208140_w m 0 + 1920 * OMA.a208140_w m 2 + 960 * OMA.a208140_w m 3 + 320 * OMA.a208140_w m 4 + 576 * OMA.a208140_w m 5 + 576 * OMA.a208140_w m 6 + 192 * OMA.a208140_w m 7 + 144 * OMA.a208140_w m 8 + 96 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 2 = (m + 1) + 1 by ring, OMA.a208140_S1 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S3 (m : ℕ) : OMA.a208140_A (m + 3) = 6400 * OMA.a208140_w m 0 + 6400 * OMA.a208140_w m 2 + 2560 * OMA.a208140_w m 3 + 640 * OMA.a208140_w m 4 + 1600 * OMA.a208140_w m 5 + 1280 * OMA.a208140_w m 6 + 320 * OMA.a208140_w m 7 + 256 * OMA.a208140_w m 8 + 128 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 3 = (m + 1) + 2 by ring, OMA.a208140_S2 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S4 (m : ℕ) : OMA.a208140_A (m + 4) = 19600 * OMA.a208140_w m 0 + 16800 * OMA.a208140_w m 2 + 5600 * OMA.a208140_w m 3 + 1120 * OMA.a208140_w m 4 + 3600 * OMA.a208140_w m 5 + 2400 * OMA.a208140_w m 6 + 480 * OMA.a208140_w m 7 + 400 * OMA.a208140_w m 8 + 160 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 4 = (m + 1) + 3 by ring, OMA.a208140_S3 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S5 (m : ℕ) : OMA.a208140_A (m + 5) = 50176 * OMA.a208140_w m 0 + 37632 * OMA.a208140_w m 2 + 10752 * OMA.a208140_w m 3 + 1792 * OMA.a208140_w m 4 + 7056 * OMA.a208140_w m 5 + 4032 * OMA.a208140_w m 6 + 672 * OMA.a208140_w m 7 + 576 * OMA.a208140_w m 8 + 192 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 5 = (m + 1) + 4 by ring, OMA.a208140_S4 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S6 (m : ℕ) : OMA.a208140_A (m + 6) = 112896 * OMA.a208140_w m 0 + 75264 * OMA.a208140_w m 2 + 18816 * OMA.a208140_w m 3 + 2688 * OMA.a208140_w m 4 + 12544 * OMA.a208140_w m 5 + 6272 * OMA.a208140_w m 6 + 896 * OMA.a208140_w m 7 + 784 * OMA.a208140_w m 8 + 224 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 6 = (m + 1) + 5 by ring, OMA.a208140_S5 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a208140_S7 (m : ℕ) : OMA.a208140_A (m + 7) = 230400 * OMA.a208140_w m 0 + 138240 * OMA.a208140_w m 2 + 30720 * OMA.a208140_w m 3 + 3840 * OMA.a208140_w m 4 + 20736 * OMA.a208140_w m 5 + 9216 * OMA.a208140_w m 6 + 1152 * OMA.a208140_w m 7 + 1024 * OMA.a208140_w m 8 + 256 * OMA.a208140_w m 9 + 16 * OMA.a208140_w m 10 := by
  rw [show m + 7 = (m + 1) + 6 by ring, OMA.a208140_S6 (m + 1), OMA.a208140_ws0 m, OMA.a208140_ws2 m, OMA.a208140_ws3 m, OMA.a208140_ws4 m, OMA.a208140_ws5 m, OMA.a208140_ws6 m, OMA.a208140_ws7 m, OMA.a208140_ws8 m, OMA.a208140_ws9 m, OMA.a208140_ws10 m]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.a208140_R0 (m : ℕ) : ((OMA.a208140_A (m + 7) : ℕ) : ℤ) =
    7 * ((OMA.a208140_A (m + 6) : ℕ) : ℤ) - 21 * ((OMA.a208140_A (m + 5) : ℕ) : ℤ) + 35 * ((OMA.a208140_A (m + 4) : ℕ) : ℤ) - 35 * ((OMA.a208140_A (m + 3) : ℕ) : ℤ) + 21 * ((OMA.a208140_A (m + 2) : ℕ) : ℤ) - 7 * ((OMA.a208140_A (m + 1) : ℕ) : ℤ) + ((OMA.a208140_A (m) : ℕ) : ℤ) + (0) := by
  rw [OMA.a208140_S7 m, OMA.a208140_S6 m, OMA.a208140_S5 m, OMA.a208140_S4 m, OMA.a208140_S3 m, OMA.a208140_S2 m, OMA.a208140_S1 m, OMA.a208140_S0 m]
  push_cast
  ring

theorem OMA.a208140_recA (m : ℕ) : ((OMA.a208140_A (m + 7) : ℕ) : ℤ) =
    7 * ((OMA.a208140_A (m + 6) : ℕ) : ℤ) - 21 * ((OMA.a208140_A (m + 5) : ℕ) : ℤ) + 35 * ((OMA.a208140_A (m + 4) : ℕ) : ℤ) - 35 * ((OMA.a208140_A (m + 3) : ℕ) : ℤ) + 21 * ((OMA.a208140_A (m + 2) : ℕ) : ℤ) - 7 * ((OMA.a208140_A (m + 1) : ℕ) : ℤ) + ((OMA.a208140_A (m) : ℕ) : ℤ) := by
  have h := OMA.a208140_R0 (m)
  linear_combination h

theorem OMA.a208140_reca (m : ℕ) : ((OMA.a208140_an (m + 9) : ℕ) : ℤ) =
    7 * ((OMA.a208140_an (m + 8) : ℕ) : ℤ) - 21 * ((OMA.a208140_an (m + 7) : ℕ) : ℤ) + 35 * ((OMA.a208140_an (m + 6) : ℕ) : ℤ) - 35 * ((OMA.a208140_an (m + 5) : ℕ) : ℤ) + 21 * ((OMA.a208140_an (m + 4) : ℕ) : ℤ) - 7 * ((OMA.a208140_an (m + 3) : ℕ) : ℤ) + ((OMA.a208140_an (m + 2) : ℕ) : ℤ) := by
  have e0 : OMA.a208140_an (m + 9) = OMA.a208140_A (m + 7) := by
    have h := OMA.a208140_aA (m + 7)
    rw [show m + 7 + 2 = m + 9 by ring] at h
    exact h
  have e1 : OMA.a208140_an (m + 8) = OMA.a208140_A (m + 6) := by
    have h := OMA.a208140_aA (m + 6)
    rw [show m + 6 + 2 = m + 8 by ring] at h
    exact h
  have e2 : OMA.a208140_an (m + 7) = OMA.a208140_A (m + 5) := by
    have h := OMA.a208140_aA (m + 5)
    rw [show m + 5 + 2 = m + 7 by ring] at h
    exact h
  have e3 : OMA.a208140_an (m + 6) = OMA.a208140_A (m + 4) := by
    have h := OMA.a208140_aA (m + 4)
    rw [show m + 4 + 2 = m + 6 by ring] at h
    exact h
  have e4 : OMA.a208140_an (m + 5) = OMA.a208140_A (m + 3) := by
    have h := OMA.a208140_aA (m + 3)
    rw [show m + 3 + 2 = m + 5 by ring] at h
    exact h
  have e5 : OMA.a208140_an (m + 4) = OMA.a208140_A (m + 2) := by
    have h := OMA.a208140_aA (m + 2)
    rw [show m + 2 + 2 = m + 4 by ring] at h
    exact h
  have e6 : OMA.a208140_an (m + 3) = OMA.a208140_A (m + 1) := by
    have h := OMA.a208140_aA (m + 1)
    rw [show m + 1 + 2 = m + 3 by ring] at h
    exact h
  have e7 : OMA.a208140_an (m + 2) = OMA.a208140_A (m) := by
    have h := OMA.a208140_aA (m)
    exact h
  have h := OMA.a208140_recA (m)
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  exact h

theorem OMA.a208140_good1 (x : Fin 1 → Fin 6 → Fin 2) : avoids x = true ↔ OMA.a208140_Row (x 0) := by
  unfold avoids
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, -⟩
    exact (OMA.a208140_avH x).mp hh 0
  · intro h
    refine ⟨(OMA.a208140_avH x).mpr (fun i => by rw [Fin.fin_one_eq_zero i]; exact h), ?_⟩
    intro i hi
    omega

set_option maxRecDepth 1000000 in
theorem OMA.a208140_lineT : (∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, ∑ u5 : Fin 2, (if OMA.a208140_Row ![u0, u1, u2, u3, u4, u5] then 1 else 0)) = 16 := by
  decide +kernel

theorem OMA.a208140_v1 : OMA.a208140_an 1 = 16 := by
  unfold OMA.a208140_an
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight OMA.a208140_good1),
    OMA.a208140_card1 (fun s : Fin 6 → Fin 2 => OMA.a208140_Row s), Finset.card_filter, OMA.a208140_sumT]
  exact OMA.a208140_lineT

theorem OMA.a208140_v2 : OMA.a208140_an 2 = 256 := by
  have h := OMA.a208140_aA 0
  rw [show 0 + 2 = 2 from rfl] at h
  rw [h]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a208140_v3 : OMA.a208140_an 3 = 1600 := by
  have h := OMA.a208140_aA 1
  rw [show 1 + 2 = 3 from rfl, show 1 = 0 + 1 from rfl, OMA.a208140_S1 0] at h
  rw [h]
  simp only [OMA.a208140_w]

set_option maxRecDepth 100000 in
theorem OMA.a208140_v4 : OMA.a208140_an 4 = 6400 := by
  have h := OMA.a208140_aA 2
  rw [show 2 + 2 = 4 from rfl, show 2 = 0 + 2 from rfl, OMA.a208140_S2 0] at h
  rw [h]
  simp only [OMA.a208140_w]

set_option maxRecDepth 100000 in
theorem OMA.a208140_v5 : OMA.a208140_an 5 = 19600 := by
  have h := OMA.a208140_aA 3
  rw [show 3 + 2 = 5 from rfl, show 3 = 0 + 3 from rfl, OMA.a208140_S3 0] at h
  rw [h]
  simp only [OMA.a208140_w]

set_option maxRecDepth 100000 in
theorem OMA.a208140_v6 : OMA.a208140_an 6 = 50176 := by
  have h := OMA.a208140_aA 4
  rw [show 4 + 2 = 6 from rfl, show 4 = 0 + 4 from rfl, OMA.a208140_S4 0] at h
  rw [h]
  simp only [OMA.a208140_w]

set_option maxRecDepth 100000 in
theorem OMA.a208140_v7 : OMA.a208140_an 7 = 112896 := by
  have h := OMA.a208140_aA 5
  rw [show 5 + 2 = 7 from rfl, show 5 = 0 + 5 from rfl, OMA.a208140_S5 0] at h
  rw [h]
  simp only [OMA.a208140_w]

set_option maxRecDepth 100000 in
theorem OMA.a208140_v8 : OMA.a208140_an 8 = 230400 := by
  have h := OMA.a208140_aA 6
  rw [show 6 + 2 = 8 from rfl, show 6 = 0 + 6 from rfl, OMA.a208140_S6 0] at h
  rw [h]
  simp only [OMA.a208140_w]

theorem OMA.a208140_recq (m : ℕ) : ((OMA.a208140_an (m + 9) : ℕ) : ℚ) =
    7 * ((OMA.a208140_an (m + 8) : ℕ) : ℚ) - 21 * ((OMA.a208140_an (m + 7) : ℕ) : ℚ) + 35 * ((OMA.a208140_an (m + 6) : ℕ) : ℚ) - 35 * ((OMA.a208140_an (m + 5) : ℕ) : ℚ) + 21 * ((OMA.a208140_an (m + 4) : ℕ) : ℚ) - 7 * ((OMA.a208140_an (m + 3) : ℕ) : ℚ) + ((OMA.a208140_an (m + 2) : ℕ) : ℚ) := by
  have h := OMA.a208140_reca (m)
  exact_mod_cast h

theorem OMA.a208140_ha (n : ℕ) : (a n : ℚ) = ((OMA.a208140_an n : ℕ) : ℚ) := by
  unfold a OMA.a208140_an
  exact Int.cast_natCast _

set_option maxHeartbeats 40000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208140.main := by
  refine ⟨?_, ?_⟩
  · have e1 : (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (((1 - X) ^ 7) : ℚ⟦X⟧) : ℚ⟦X⟧) =
        C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 0) - C (7 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 1) + C (21 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 2) - C (35 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 3) + C (35 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 4) - C (21 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 5) + C (7 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 6) - C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 7) := by
      simp only [map_ofNat, map_one]
      ring
    have e2 : ((16 * X * (1 + X) * (1 + 8 * X + X ^ 2)) : ℚ⟦X⟧) =
        C (16 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 1) + C (144 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 2) + C (144 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 3) + C (16 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 4) := by
      simp only [map_ofNat, map_one]
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8]
    | 1 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 2 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 3 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 4 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 5 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 6 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 7 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | 8 => simp [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8] <;> norm_num
    | (m + 9) =>
      have s1 : m + 9 - 1 = m + 8 := by omega
      have s2 : m + 9 - 2 = m + 7 := by omega
      have s3 : m + 9 - 3 = m + 6 := by omega
      have s4 : m + 9 - 4 = m + 5 := by omega
      have s5 : m + 9 - 5 = m + 4 := by omega
      have s6 : m + 9 - 6 = m + 3 := by omega
      have s7 : m + 9 - 7 = m + 2 := by omega
      have c0 : (0 : ℕ) ≤ m + 9 := by omega
      have c1 : (1 : ℕ) ≤ m + 9 := by omega
      have c2 : (2 : ℕ) ≤ m + 9 := by omega
      have c3 : (3 : ℕ) ≤ m + 9 := by omega
      have c4 : (4 : ℕ) ≤ m + 9 := by omega
      have c5 : (5 : ℕ) ≤ m + 9 := by omega
      have c6 : (6 : ℕ) ≤ m + 9 := by omega
      have c7 : (7 : ℕ) ≤ m + 9 := by omega
      have z0 : ¬ (m + 9 < 1) := by omega
      have z1 : ¬ (m + 8 < 1) := by omega
      have z2 : ¬ (m + 7 < 1) := by omega
      have z3 : ¬ (m + 6 < 1) := by omega
      have z4 : ¬ (m + 5 < 1) := by omega
      have z5 : ¬ (m + 4 < 1) := by omega
      have z6 : ¬ (m + 3 < 1) := by omega
      have z7 : ¬ (m + 2 < 1) := by omega
      have y1 : ¬ (m + 9 - 1 = 0) := by omega
      have y2 : ¬ (m + 9 - 2 = 0) := by omega
      have y3 : ¬ (m + 9 - 3 = 0) := by omega
      have y4 : ¬ (m + 9 - 4 = 0) := by omega
      have hr := OMA.a208140_recq m
      simp only [s1, s2, s3, s4, s5, s6, s7, c0, c1, c2, c3, c4, c5, c6, c7, z0, z1, z2, z3, z4, z5, z6, z7, y1, y2, y3, y4, if_true, if_false, Nat.sub_zero, OMA.a208140_ha]
      first | linarith | (simp; linarith)
  · intro n hn
    rcases Nat.lt_or_ge n 9 with hlt | hge
    · interval_cases n
      · norm_num [OMA.a208140_ha, OMA.a208140_v1, OMA.a208140_v2, OMA.a208140_v3, OMA.a208140_v4, OMA.a208140_v5, OMA.a208140_v6, OMA.a208140_v7, OMA.a208140_v8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      have hr := OMA.a208140_recq m
      simp only [OMA.a208140_ha]
      linarith
